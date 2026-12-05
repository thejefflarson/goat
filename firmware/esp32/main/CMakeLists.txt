if(NOT DEFINED ENV{GOAT_PROGRAM})
  message(FATAL_ERROR "set GOAT_PROGRAM to a goat .wasm named program.wasm; build.sh does")
endif()

idf_component_register(
  SRCS main.c natives.c
  INCLUDE_DIRS .
  REQUIRES wamr esp_driver_gpio esp_timer freertos esp_system)

target_add_binary_data(${COMPONENT_LIB} "$ENV{GOAT_PROGRAM}" BINARY)
