cmake_minimum_required(VERSION 3.21)
project(stem_cas VERSION 1.1.0 LANGUAGES CXX)

option(STEM_CAS_NO_EXCEPTIONS_RTTI "Compile stem_cas without C++ exceptions and RTTI" OFF)
option(STEM_CAS_WARNINGS_AS_ERRORS "Treat compiler warnings as errors in stem_cas" ${PROJECT_IS_TOP_LEVEL})
option(STEM_CAS_BUILD_TESTS "Build stem_cas unit tests and header purity checks" ${PROJECT_IS_TOP_LEVEL})

if(STEM_CAS_BUILD_TESTS)
    enable_testing()
endif()

if(NOT TARGET keel::keel)
    find_package(keel QUIET CONFIG)
endif()
if(NOT TARGET keel::keel)
    include(FetchContent)
    if(EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/../keel/CMakeLists.txt" AND NOT DEFINED FETCHCONTENT_SOURCE_DIR_KEEL)
        set(FETCHCONTENT_SOURCE_DIR_KEEL "${CMAKE_CURRENT_SOURCE_DIR}/../keel" CACHE PATH "Local keel checkout")
    elseif(EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/../../keelcpp/keel/CMakeLists.txt" AND NOT DEFINED FETCHCONTENT_SOURCE_DIR_KEEL)
        set(FETCHCONTENT_SOURCE_DIR_KEEL "${CMAKE_CURRENT_SOURCE_DIR}/../../keelcpp/keel" CACHE PATH "Local keel checkout")
    endif()
    if(STEM_CAS_NO_EXCEPTIONS_RTTI)
        set(KEEL_NO_EXCEPTIONS_RTTI ON CACHE BOOL "" FORCE)
    endif()
    FetchContent_Declare(
        keel
        GIT_REPOSITORY https://github.com/keelcpp/keel.git
        GIT_TAG        4d7151744f7963edfaf5bb50a701efac344f769e
    )
    FetchContent_MakeAvailable(keel)
endif()

if(NOT TARGET keel::bignum)
    find_package(keel_bignum QUIET CONFIG)
    if(TARGET keel::keel_bignum AND NOT TARGET keel::bignum)
        add_library(keel::bignum ALIAS keel::keel_bignum)
    endif()
endif()
if(NOT TARGET keel::bignum)
    include(FetchContent)
    set(KEEL_BIGNUM_BUILD_TESTS OFF CACHE BOOL "" FORCE)
    if(STEM_CAS_NO_EXCEPTIONS_RTTI)
        set(KEEL_BIGNUM_NO_EXCEPTIONS_RTTI ON CACHE BOOL "" FORCE)
    endif()
    if(EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/../bignum/CMakeLists.txt" AND NOT DEFINED FETCHCONTENT_SOURCE_DIR_KEEL_BIGNUM)
        set(FETCHCONTENT_SOURCE_DIR_KEEL_BIGNUM "${CMAKE_CURRENT_SOURCE_DIR}/../bignum" CACHE PATH "Local keel_bignum checkout")
    elseif(EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/../../keelcpp/bignum/CMakeLists.txt" AND NOT DEFINED FETCHCONTENT_SOURCE_DIR_KEEL_BIGNUM)
        set(FETCHCONTENT_SOURCE_DIR_KEEL_BIGNUM "${CMAKE_CURRENT_SOURCE_DIR}/../../keelcpp/bignum" CACHE PATH "Local keel_bignum checkout")
    endif()
    FetchContent_Declare(
        keel_bignum
        GIT_REPOSITORY https://github.com/keelcpp/bignum.git
        GIT_TAG        8b4c3f11830d626cf2cb7ce6d3fbb97ed6413300
    )
    FetchContent_MakeAvailable(keel_bignum)
endif()

add_library(stem_cas STATIC
    src/core/expr.cpp
    src/core/diff.cpp
    src/core/parser.cpp
    src/core/series.cpp
    src/core/simplify.cpp
    src/core/symsolve.cpp
    src/poly/upoly.cpp
    src/poly/sturm.cpp
    src/poly/solve.cpp
    src/poly/algebraic.cpp
    src/poly/modcpoly.cpp
    src/poly/fppoly.cpp
    src/poly/zassenhaus.cpp
    src/poly/groebner.cpp
    src/integrate/ratint.cpp
    src/integrate/verify.cpp
    src/linalg/symmatrix.cpp
    src/ode/dsolve.cpp
    src/rubi/rules.cpp
    src/transform/fourier.cpp
    src/transform/laplace.cpp
    src/transform/ztrans.cpp
    src/toolbox/common.cpp
    src/toolbox/syms_decl.cpp
    src/toolbox/algebra_calc.cpp
    src/toolbox/dsolve_driver.cpp
)
add_library(stem::cas ALIAS stem_cas)

target_link_libraries(stem_cas PUBLIC keel::keel keel::bignum)

target_compile_features(stem_cas PUBLIC cxx_std_20)
set_target_properties(stem_cas PROPERTIES
    CXX_STANDARD 20
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
    POSITION_INDEPENDENT_CODE ON
)

target_include_directories(stem_cas PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>
    $<INSTALL_INTERFACE:include>
)
target_include_directories(stem_cas PRIVATE
    ${CMAKE_CURRENT_SOURCE_DIR}/src
)

if(MSVC)
    target_compile_options(stem_cas PRIVATE /W4 /utf-8 $<$<CXX_COMPILER_ID:MSVC>:/MP> /bigobj)
    if(STEM_CAS_WARNINGS_AS_ERRORS)
        target_compile_options(stem_cas PRIVATE /WX)
    endif()
    if(STEM_CAS_NO_EXCEPTIONS_RTTI)
        string(REGEX REPLACE "/EH[a-z]+" "" CMAKE_CXX_FLAGS "${CMAKE_CXX_FLAGS}")
        string(REGEX REPLACE "/GR" "" CMAKE_CXX_FLAGS "${CMAKE_CXX_FLAGS}")
        target_compile_options(stem_cas PUBLIC /EHs-c- /GR-)
        target_compile_definitions(stem_cas PUBLIC _HAS_EXCEPTIONS=0)
    endif()
else()
    target_compile_options(stem_cas PRIVATE -Wall -Wextra -Wpedantic)
    if(STEM_CAS_WARNINGS_AS_ERRORS)
        target_compile_options(stem_cas PRIVATE -Werror)
    endif()
    if(STEM_CAS_NO_EXCEPTIONS_RTTI)
        target_compile_options(stem_cas PUBLIC -fno-exceptions -fno-rtti)
    endif()
endif()

if(COMMAND keel_enforce_guidelines)
    keel_enforce_guidelines(stem_cas
        SCOPE ALL
        BAN_RAW_INTS ALL
        BAN_RAW_FLOATS ALL
        ALLOWED_ANGLE_PREFIXES "keel/" "stem/"
        HEADERS_DIR "${CMAKE_CURRENT_SOURCE_DIR}/include"
        STANDALONE_HEADERS ${STEM_CAS_BUILD_TESTS}
        TEST_NAME test_guidelines_headers
        WARNINGS OFF
    )
endif()

include(CMakePackageConfigHelpers)
install(TARGETS stem_cas EXPORT stem_casTargets
    ARCHIVE DESTINATION lib
    LIBRARY DESTINATION lib
    RUNTIME DESTINATION bin
)
install(DIRECTORY include/stem DESTINATION include)
install(EXPORT stem_casTargets
    FILE stem_casTargets.cmake
    NAMESPACE stem::
    DESTINATION lib/cmake/stem_cas
)
configure_package_config_file(
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake/stem_casConfig.cmake.in"
    "${CMAKE_CURRENT_BINARY_DIR}/stem_casConfig.cmake"
    INSTALL_DESTINATION lib/cmake/stem_cas
)
write_basic_package_version_file(
    "${CMAKE_CURRENT_BINARY_DIR}/stem_casConfigVersion.cmake"
    VERSION ${PROJECT_VERSION}
    COMPATIBILITY SameMajorVersion
)
install(FILES
    "${CMAKE_CURRENT_BINARY_DIR}/stem_casConfig.cmake"
    "${CMAKE_CURRENT_BINARY_DIR}/stem_casConfigVersion.cmake"
    DESTINATION lib/cmake/stem_cas
)

if(STEM_CAS_BUILD_TESTS)
    add_executable(test_cas tests/test_cas.cpp)
    target_link_libraries(test_cas PRIVATE stem::cas)
    if(MSVC)
        target_compile_options(test_cas PRIVATE /W4 /utf-8 $<$<CXX_COMPILER_ID:MSVC>:/MP> /bigobj)
        if(STEM_CAS_WARNINGS_AS_ERRORS)
            target_compile_options(test_cas PRIVATE /WX)
        endif()
    else()
        target_compile_options(test_cas PRIVATE -Wall -Wextra -Wpedantic)
        if(STEM_CAS_WARNINGS_AS_ERRORS)
            target_compile_options(test_cas PRIVATE -Werror)
        endif()
    endif()
    if(COMMAND keel_enforce_guidelines)
        keel_enforce_guidelines(test_cas
            SCOPE ALL
            BAN_RAW_INTS ALL
            BAN_RAW_FLOATS ALL
            ALLOWED_ANGLE_PREFIXES "keel/" "stem/"
            WARNINGS OFF
        )
    endif()
    add_test(NAME test_cas COMMAND test_cas)

    add_executable(test_cas_suite
        tests/cas_suite_main.cpp
        tests/num/bigint_test.cpp
        tests/num/rational_test.cpp
        tests/num/ifactor_test.cpp
        tests/core/expr_test.cpp
        tests/core/diff_test.cpp
        tests/core/rootof_test.cpp
        tests/core/parser_test.cpp
        tests/core/subs_test.cpp
        tests/core/eval_test.cpp
        tests/core/expand_test.cpp
        tests/core/series_test.cpp
        tests/core/simplify_test.cpp
        tests/core/symsolve_test.cpp
        tests/poly/upoly_test.cpp
        tests/poly/sturm_test.cpp
        tests/poly/solve_test.cpp
        tests/poly/algebraic_test.cpp
        tests/poly/modcpoly_test.cpp
        tests/poly/fppoly_test.cpp
        tests/poly/zassenhaus_test.cpp
        tests/poly/groebner_test.cpp
        tests/integrate/ratint_test.cpp
        tests/linalg/symmatrix_test.cpp
        tests/ode/dsolve_test.cpp
        tests/corpus_runner_test.cpp
        tests/corpus_runner.cpp
        tests/rubi/rules_test.cpp
        tests/transform/fourier_test.cpp
        tests/transform/laplace_test.cpp
        tests/transform/ztrans_test.cpp
    )
    target_include_directories(test_cas_suite PRIVATE
        ${CMAKE_CURRENT_SOURCE_DIR}/tests
        ${CMAKE_CURRENT_SOURCE_DIR}/src
    )
    target_link_libraries(test_cas_suite PRIVATE stem::cas)
    if(MSVC)
        target_compile_options(test_cas_suite PRIVATE /utf-8 $<$<CXX_COMPILER_ID:MSVC>:/MP> /bigobj)
    endif()
    add_test(NAME test_cas_suite COMMAND test_cas_suite)

    get_target_property(KEEL_CORE_INC_DIRS keel::keel INTERFACE_INCLUDE_DIRECTORIES)
    get_target_property(KEEL_BIGNUM_INC_DIRS keel::bignum INTERFACE_INCLUDE_DIRECTORIES)
    set(KEEL_DEP_INC_CLEAN "")
    foreach(IDIR IN LISTS KEEL_CORE_INC_DIRS KEEL_BIGNUM_INC_DIRS)
        string(REGEX REPLACE "\\$<BUILD_INTERFACE:([^>]+)>" "\\1" IDIR_STRIPPED "${IDIR}")
        if(NOT IDIR_STRIPPED MATCHES "\\$<INSTALL_INTERFACE:" AND EXISTS "${IDIR_STRIPPED}")
            list(APPEND KEEL_DEP_INC_CLEAN "${IDIR_STRIPPED}")
        endif()
    endforeach()
    list(REMOVE_DUPLICATES KEEL_DEP_INC_CLEAN)
    string(REPLACE ";" "|" KEEL_DEP_INC_JOINED "${KEEL_DEP_INC_CLEAN}")
    string(REPLACE ";" "|" KEEL_STD_INC_JOINED "${CMAKE_CXX_STANDARD_INCLUDE_DIRECTORIES}")

    add_test(
        NAME test_header_purity
        COMMAND ${CMAKE_COMMAND}
            "-DKEEL_INCLUDE_DIR=${CMAKE_CURRENT_SOURCE_DIR}/include"
            "-DKEEL_DEP_INC_DIRS=${KEEL_DEP_INC_JOINED}"
            "-DCOMPILER_PATH=${CMAKE_CXX_COMPILER}"
            "-DCOMPILER_ID=${CMAKE_CXX_COMPILER_ID}"
            "-DSTD_INC_DIRS=${KEEL_STD_INC_JOINED}"
            "-DCMAKE_BINARY_DIR=${CMAKE_CURRENT_BINARY_DIR}"
            -P "${CMAKE_CURRENT_SOURCE_DIR}/cmake/CheckHeaderPurity.cmake"
    )
endif()
