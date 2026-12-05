import No95PairCertificate

/-! Kernel-checked shift mask certificate rows 476 through 549. -/
namespace No95
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem certificate_chunk_6 :
    ((pairCertificate.drop 476).take 74).all
      (fun (p, mask) => calculateShiftMask p == mask) = true := by
  decide
end No95
