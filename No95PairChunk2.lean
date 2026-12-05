import No95PairCertificate

/-! Kernel-checked shift mask certificate rows 180 through 253. -/
namespace No95
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem certificate_chunk_2 :
    ((pairCertificate.drop 180).take 74).all
      (fun (p, mask) => calculateShiftMask p == mask) = true := by
  decide
end No95
