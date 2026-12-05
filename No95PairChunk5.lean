import No95PairCertificate

/-! Kernel-checked shift mask certificate rows 402 through 475. -/
namespace No95
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem certificate_chunk_5 :
    ((pairCertificate.drop 402).take 74).all
      (fun (p, mask) => calculateShiftMask p == mask) = true := by
  decide
end No95
