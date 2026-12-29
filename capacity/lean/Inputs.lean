import Rational

-- Exact endpoints of the port export, in the named units.
namespace Capacity.Port
-- V
def ready_HLo : Q := (-50000001) / 1000000000
def ready_HHi : Q := (55000001) / 1000000000
def ready_LLo : Q := (-45000001) / 1000000000
def ready_LHi : Q := (45000001) / 1000000000
def recovery_HLo : Q := (-60000001) / 1000000000
def recovery_HHi : Q := (235000001) / 1000000000
def recovery_LLo : Q := (-95000001) / 1000000000
def recovery_LHi : Q := (195000001) / 1000000000
def selected_HLo : Q := (-165000001) / 1000000000
def selected_HHi : Q := (235000001) / 1000000000
def selected_LLo : Q := (-95000001) / 1000000000
def selected_LHi : Q := (320000001) / 1000000000
-- mA
def idle_H_ILo : Q := (35) / 1000000000
def idle_H_IHi : Q := (271) / 1000000000
def idle_L_ILo : Q := (508) / 1000000000
def idle_L_IHi : Q := (401890) / 1000000000
def rec_H_ILo : Q := (35) / 1000000000
def rec_H_IHi : Q := (271) / 1000000000
def rec_L_ILo : Q := (41) / 1000000000
def rec_L_IHi : Q := (2212100) / 1000000000
def IHLo : Q := (-506780) / 1000000000
def IHHi : Q := (531) / 1000000000
def ILLo : Q := (41) / 1000000000
def ILHi : Q := (1335177687) / 1000000000
def loadLo : Q := (-183860330) / 1000000000
def loadHi : Q := (769066387) / 1000000000
def fastLo : Q := (686815713) / 1000000000
def fastHi : Q := (796524221) / 1000000000
def signalLo : Q := (531360803) / 1000000000
def signalHi : Q := (853338306) / 1000000000
def plateau_ILLo : Q := (201355887) / 1000000000
def plateau_ILHi : Q := (1335177687) / 1000000000
-- fC
def QHLo : Q := (274135849) / 1000000000
def QHHi : Q := (979945290) / 1000000000
def QLLo : Q := (201506088) / 1000000000
def QLHi : Q := (979945290) / 1000000000
def zHLo : Q := (-236395987) / 1000000000
def zHHi : Q := (1177531317) / 1000000000
def zLLo : Q := (-370557001) / 1000000000
def zLHi : Q := (1191350479) / 1000000000
def plateau_QHLo : Q := (274135849) / 1000000000
def plateau_QHHi : Q := (704485384) / 1000000000
def at990_QHLo : Q := (571292894) / 1000000000
def at990_QHHi : Q := (890789699) / 1000000000
def above930_QHLo : Q := (511999097) / 1000000000
def above930_QHHi : Q := (704111633) / 1000000000
def above930_QLLo : Q := (408293702) / 1000000000
def above930_QLHi : Q := (696964217) / 1000000000
-- fF
def idle_H_ddLo : Q := (797777684) / 1000000000
def idle_H_ddHi : Q := (862240186) / 1000000000
def idle_L_ddLo : Q := (797776762) / 1000000000
def idle_L_ddHi : Q := (862240175) / 1000000000
def idle_H_dsLo : Q := (-1) / 1000000000
def idle_H_dsHi : Q := (1) / 1000000000
def idle_L_dsLo : Q := (32) / 1000000000
def idle_L_dsHi : Q := (37665) / 1000000000
def rec_H_ddLo : Q := (797777684) / 1000000000
def rec_H_ddHi : Q := (862240186) / 1000000000
def rec_L_ddLo : Q := (797772027) / 1000000000
def rec_L_ddHi : Q := (862240186) / 1000000000
def rec_H_dsLo : Q := (-1) / 1000000000
def rec_H_dsHi : Q := (1) / 1000000000
def rec_L_dsLo : Q := (0) / 1000000000
def rec_L_dsHi : Q := (226152) / 1000000000
-- per1000
def load_aLo : Q := (513999999999) / 1000000000
def load_aHi : Q := (514000000001) / 1000000000
def load_bLo : Q := (165999999999) / 1000000000
def load_bHi : Q := (166000000001) / 1000000000
def fast_aLo : Q := (515999999999) / 1000000000
def fast_aHi : Q := (516000000001) / 1000000000
def fast_bLo : Q := (115999999999) / 1000000000
def fast_bHi : Q := (116000000001) / 1000000000
def signal_aLo : Q := (521999999999) / 1000000000
def signal_aHi : Q := (522000000001) / 1000000000
def signal_bLo : Q := (0) / 1000000000
def signal_bHi : Q := (0) / 1000000000
end Capacity.Port
