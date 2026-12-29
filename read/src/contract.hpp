#pragma once
// Compile the checked values and their exact spelling into the same binary.
namespace spec {
#define VALUE(key,unit,x) inline constexpr auto key = x;
#include "../contract.def"
#undef VALUE
inline constexpr char text[] =
#define VALUE(key,unit,x) "VALUE(" #key "," #unit "," #x ")\n"
#include "../contract.def"
#undef VALUE
;
static_assert(version==1 && supply==1 && offset==30 && plateauMin==980 &&
              release==.003 && readyBy==16 && baseAlpha==.5 && storageShunt==.2);
}
