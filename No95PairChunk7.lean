import No95PairCertificate

/-! Kernel-checked shift mask certificate rows 550 through 619. -/
namespace No95
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem certificate_chunk_7 :
    ((pairCertificate.drop 550).take 70).all
      (fun (p, mask) => calculateShiftMask p == mask) = true := by
  decide
end No95
