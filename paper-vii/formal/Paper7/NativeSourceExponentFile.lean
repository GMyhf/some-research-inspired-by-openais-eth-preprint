import Paper7.NativeOriginalSourceFactors
import Paper7.NativeFixedBlocks

/-! A finite rectangular address is serialized group, tile, then mode.
Every field is a real padded MSB binary exponent, with leading zeros. -/
namespace Paper7.NativeSourceProduct
open NativeBinary NativeMoment

def exponentFile (H K R G:ℕ) (ex:ℕ→ℕ→ℕ→ℕ):List Bool:=
  blocks G (fun g=>blocks R (fun r=>indexFile H K (ex g r)))

theorem exponent_length (H K R G:ℕ) (ex:ℕ→ℕ→ℕ→ℕ):
    (exponentFile H K R G ex).length=H*K*R*G:=by
  have inner (g:ℕ):(blocks R (fun r=>indexFile H K (ex g r))).length=R*(K*H):=
    blocks_length _ _ _ (fun r=>index_length _ _ _)
  rw [exponentFile,blocks_length _ _ _ inner]
  ring

theorem exponent_field (H K R G:ℕ) (ex:ℕ→ℕ→ℕ→ℕ) (a:ℕ) (m:ℤ→Bool)
    (raw:view m a (exponentFile H K R G ex).length=exponentFile H K R G ex)
    (g r k:ℕ) (hg:g<G) (hr:r<R) (hk:k<K):
    view m (a+(H*K*R)*g+(H*K)*r+H*k) H=(BitStream.low H (ex g r k) []).reverse:=by
  have inner (g:ℕ):(blocks R (fun r=>indexFile H K (ex g r))).length=R*(K*H):=
    blocks_length _ _ _ (fun r=>index_length _ _ _)
  have group_:=blocks_field (R*(K*H)) G a g (fun g=>blocks R (fun r=>indexFile H K (ex g r))) inner m hg raw
  have tile_:=blocks_field (K*H) R (a+(R*(K*H))*g) r (fun r=>indexFile H K (ex g r))
    (fun r=>index_length _ _ _) m hr (by simpa only [inner] using group_)
  have tileRaw:view m (a+(R*(K*H))*g+(K*H)*r) (indexFile H K (ex g r)).length=indexFile H K (ex g r):=by
    rw [index_length]
    exact tile_
  have field_:=blocks_field H K (a+(R*(K*H))*g+(K*H)*r) k
    (fun k=>(BitStream.low H (ex g r k) []).reverse)
    (fun _=>by simp only [List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]) m hk
    tileRaw
  convert field_ using 1
  congr 2
  ring

#print axioms exponent_field
end Paper7.NativeSourceProduct
