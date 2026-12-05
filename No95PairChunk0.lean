import No95PairCertificate

/-! Kernel-checked shift mask certificate rows 32 through 105. -/
namespace No95
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem certificate_chunk_0 :
    ((pairCertificate.drop 32).take 74).all
      (fun (p, mask) => calculateShiftMask p == mask) = true := by
  decide
end No95
