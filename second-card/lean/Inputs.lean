import Rational

-- Exact endpoints of the port export, in the named units.
namespace Capacity.Port
-- V
def ready_HLo : Q := (-55000001) / 1000000000
def ready_HHi : Q := (60000001) / 1000000000
def ready_LLo : Q := (-45000001) / 1000000000
def ready_LHi : Q := (45000001) / 1000000000
def recovery_HLo : Q := (-80000001) / 1000000000
def recovery_HHi : Q := (245000001) / 1000000000
def recovery_LLo : Q := (-95000001) / 1000000000
def recovery_LHi : Q := (195000001) / 1000000000
def selected_HLo : Q := (-165000001) / 1000000000
def selected_HHi : Q := (245000001) / 1000000000
def selected_LLo : Q := (-95000001) / 1000000000
def selected_LHi : Q := (305000001) / 1000000000
-- mA
def idle_H_ILo : Q := (80) / 1000000000
def idle_H_IHi : Q := (692) / 1000000000
def idle_L_ILo : Q := (954) / 1000000000
def idle_L_IHi : Q := (1051096) / 1000000000
def rec_H_ILo : Q := (80) / 1000000000
def rec_H_IHi : Q := (692) / 1000000000
def rec_L_ILo : Q := (90) / 1000000000
def rec_L_IHi : Q := (5618121) / 1000000000
def IHLo : Q := (-1187248) / 1000000000
def IHHi : Q := (2868) / 1000000000
def ILLo : Q := (89) / 1000000000
def ILHi : Q := (1406682423) / 1000000000
def loadLo : Q := (-203783146) / 1000000000
def loadHi : Q := (731800915) / 1000000000
def fastLo : Q := (633391057) / 1000000000
def fastHi : Q := (792064372) / 1000000000
def signalLo : Q := (470350098) / 1000000000
def signalHi : Q := (841027297) / 1000000000
def plateau_ILLo : Q := (122794956) / 1000000000
def plateau_ILHi : Q := (1406682423) / 1000000000
-- fC
def QHLo : Q := (222894148) / 1000000000
def QHHi : Q := (875505616) / 1000000000
def QLLo : Q := (175466993) / 1000000000
def QLHi : Q := (875505616) / 1000000000
def zHLo : Q := (-254617255) / 1000000000
def zHHi : Q := (1168355782) / 1000000000
def zLLo : Q := (-372322516) / 1000000000
def zLHi : Q := (1107565782) / 1000000000
def plateau_QHLo : Q := (222894148) / 1000000000
def plateau_QHHi : Q := (645858675) / 1000000000
def at990_QHLo : Q := (516385551) / 1000000000
def at990_QHHi : Q := (787609308) / 1000000000
def above930_QHLo : Q := (458018451) / 1000000000
def above930_QHHi : Q := (645858675) / 1000000000
def above930_QLLo : Q := (385192283) / 1000000000
def above930_QLHi : Q := (644334892) / 1000000000
-- fF
def idle_H_ddLo : Q := (785252545) / 1000000000
def idle_H_ddHi : Q := (857187067) / 1000000000
def idle_L_ddLo : Q := (785250199) / 1000000000
def idle_L_ddHi : Q := (857187048) / 1000000000
def idle_H_dsLo : Q := (-1) / 1000000000
def idle_H_dsHi : Q := (1) / 1000000000
def idle_L_dsLo : Q := (42) / 1000000000
def idle_L_dsHi : Q := (67008) / 1000000000
def rec_H_ddLo : Q := (785252545) / 1000000000
def rec_H_ddHi : Q := (857187067) / 1000000000
def rec_L_ddLo : Q := (785238731) / 1000000000
def rec_L_ddHi : Q := (857187067) / 1000000000
def rec_H_dsLo : Q := (-1) / 1000000000
def rec_H_dsHi : Q := (1) / 1000000000
def rec_L_dsLo : Q := (0) / 1000000000
def rec_L_dsHi : Q := (389280) / 1000000000
-- per1000
def load_aLo : Q := (531999999999) / 1000000000
def load_aHi : Q := (532000000001) / 1000000000
def load_bLo : Q := (193999999999) / 1000000000
def load_bHi : Q := (194000000001) / 1000000000
def fast_aLo : Q := (547999999999) / 1000000000
def fast_aHi : Q := (548000000001) / 1000000000
def fast_bLo : Q := (141999999999) / 1000000000
def fast_bHi : Q := (142000000001) / 1000000000
def signal_aLo : Q := (563999999999) / 1000000000
def signal_aHi : Q := (564000000001) / 1000000000
def signal_bLo : Q := (29999999999) / 1000000000
def signal_bHi : Q := (30000000001) / 1000000000
end Capacity.Port
