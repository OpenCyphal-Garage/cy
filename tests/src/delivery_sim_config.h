// The configuration of the library for the delivery simulator: the nodes in the same process use different settings.
#pragma once
#include <stdint.h>

#ifdef __cplusplus
extern "C"
#else
extern
#endif
  int64_t delivery_sim_transit_max_us;

#define CY_CONFIG_TRANSIT_MAX_us delivery_sim_transit_max_us
