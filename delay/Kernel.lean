import Grid
namespace Delay.Grid
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
/- Each row is checked separately to limit peak memory. -/
theorem k0_0 : row 0 0 250 = true := by decide +kernel
theorem k0_1 : row 0 250 650 = true := by decide +kernel
theorem k0_2 : row 0 650 1000 = true := by decide +kernel
theorem k0_3 : row 0 1000 1200 = true := by decide +kernel
theorem k0_4 : row 0 1200 1300 = true := by decide +kernel
theorem k0_5 : row 0 1300 1350 = true := by decide +kernel
theorem k0_6 : row 0 1350 1400 = true := by decide +kernel
theorem k0_7 : row 0 1400 1410 = true := by decide +kernel
theorem k0_8 : row 0 1410 1425 = true := by decide +kernel
theorem k0_9 : row 0 1425 1450 = true := by decide +kernel
theorem k0_10 : row 0 1450 1500 = true := by decide +kernel
theorem k0_11 : row 0 1500 1560 = true := by decide +kernel
theorem k0_12 : row 0 1560 1652 = true := by decide +kernel
theorem b0 : batch 0 = true := by
  simp only [batch,edges,List.all_cons,List.all_nil, Bool.and_true, k0_0, k0_1, k0_2, k0_3, k0_4, k0_5, k0_6, k0_7, k0_8, k0_9, k0_10, k0_11, k0_12]
theorem k1_0 : row 1 0 250 = true := by decide +kernel
theorem k1_1 : row 1 250 650 = true := by decide +kernel
theorem k1_2 : row 1 650 1000 = true := by decide +kernel
theorem k1_3 : row 1 1000 1200 = true := by decide +kernel
theorem k1_4 : row 1 1200 1300 = true := by decide +kernel
theorem k1_5 : row 1 1300 1350 = true := by decide +kernel
theorem k1_6 : row 1 1350 1400 = true := by decide +kernel
theorem k1_7 : row 1 1400 1410 = true := by decide +kernel
theorem k1_8 : row 1 1410 1425 = true := by decide +kernel
theorem k1_9 : row 1 1425 1450 = true := by decide +kernel
theorem k1_10 : row 1 1450 1500 = true := by decide +kernel
theorem k1_11 : row 1 1500 1560 = true := by decide +kernel
theorem k1_12 : row 1 1560 1652 = true := by decide +kernel
theorem b1 : batch 1 = true := by
  simp only [batch,edges,List.all_cons,List.all_nil, Bool.and_true, k1_0, k1_1, k1_2, k1_3, k1_4, k1_5, k1_6, k1_7, k1_8, k1_9, k1_10, k1_11, k1_12]
theorem k2_0 : row 2 0 250 = true := by decide +kernel
theorem k2_1 : row 2 250 650 = true := by decide +kernel
theorem k2_2 : row 2 650 1000 = true := by decide +kernel
theorem k2_3 : row 2 1000 1200 = true := by decide +kernel
theorem k2_4 : row 2 1200 1300 = true := by decide +kernel
theorem k2_5 : row 2 1300 1350 = true := by decide +kernel
theorem k2_6 : row 2 1350 1400 = true := by decide +kernel
theorem k2_7 : row 2 1400 1410 = true := by decide +kernel
theorem k2_8 : row 2 1410 1425 = true := by decide +kernel
theorem k2_9 : row 2 1425 1450 = true := by decide +kernel
theorem k2_10 : row 2 1450 1500 = true := by decide +kernel
theorem k2_11 : row 2 1500 1560 = true := by decide +kernel
theorem k2_12 : row 2 1560 1652 = true := by decide +kernel
theorem b2 : batch 2 = true := by
  simp only [batch,edges,List.all_cons,List.all_nil, Bool.and_true, k2_0, k2_1, k2_2, k2_3, k2_4, k2_5, k2_6, k2_7, k2_8, k2_9, k2_10, k2_11, k2_12]
theorem k3_0 : row 3 0 250 = true := by decide +kernel
theorem k3_1 : row 3 250 650 = true := by decide +kernel
theorem k3_2 : row 3 650 1000 = true := by decide +kernel
theorem k3_3 : row 3 1000 1200 = true := by decide +kernel
theorem k3_4 : row 3 1200 1300 = true := by decide +kernel
theorem k3_5 : row 3 1300 1350 = true := by decide +kernel
theorem k3_6 : row 3 1350 1400 = true := by decide +kernel
theorem k3_7 : row 3 1400 1410 = true := by decide +kernel
theorem k3_8 : row 3 1410 1425 = true := by decide +kernel
theorem k3_9 : row 3 1425 1450 = true := by decide +kernel
theorem k3_10 : row 3 1450 1500 = true := by decide +kernel
theorem k3_11 : row 3 1500 1560 = true := by decide +kernel
theorem k3_12 : row 3 1560 1652 = true := by decide +kernel
theorem b3 : batch 3 = true := by
  simp only [batch,edges,List.all_cons,List.all_nil, Bool.and_true, k3_0, k3_1, k3_2, k3_3, k3_4, k3_5, k3_6, k3_7, k3_8, k3_9, k3_10, k3_11, k3_12]
theorem k4_0 : row 4 0 250 = true := by decide +kernel
theorem k4_1 : row 4 250 650 = true := by decide +kernel
theorem k4_2 : row 4 650 1000 = true := by decide +kernel
theorem k4_3 : row 4 1000 1200 = true := by decide +kernel
theorem k4_4 : row 4 1200 1300 = true := by decide +kernel
theorem k4_5 : row 4 1300 1350 = true := by decide +kernel
theorem k4_6 : row 4 1350 1400 = true := by decide +kernel
theorem k4_7 : row 4 1400 1410 = true := by decide +kernel
theorem k4_8 : row 4 1410 1425 = true := by decide +kernel
theorem k4_9 : row 4 1425 1450 = true := by decide +kernel
theorem k4_10 : row 4 1450 1500 = true := by decide +kernel
theorem k4_11 : row 4 1500 1560 = true := by decide +kernel
theorem k4_12 : row 4 1560 1652 = true := by decide +kernel
theorem b4 : batch 4 = true := by
  simp only [batch,edges,List.all_cons,List.all_nil, Bool.and_true, k4_0, k4_1, k4_2, k4_3, k4_4, k4_5, k4_6, k4_7, k4_8, k4_9, k4_10, k4_11, k4_12]
theorem verified : (List.range 5).all batch = true := by
  rw [show List.range 5 = [0,1,2,3,4] by decide]
  simp only [List.all_cons,List.all_nil,Bool.and_true,b0,b1,b2,b3,b4]
#print axioms verified
end Delay.Grid
