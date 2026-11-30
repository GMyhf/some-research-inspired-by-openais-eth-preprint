import Paper7.NativeMersenneCEOriginalTable

/-! The exact binary order of the rational lift of the whole subtable
built after the graph-only CE sweep, and the direct operation count. -/
noncomputable section
namespace Paper7.NativeMersenne.GraphFirst
open NativePackets NativeCauchy
open scoped BigOperators

theorem sum_order (s p:ℕ):
    let V:=∑β:Table s,sourceValue ℚ s p β
    V≠0 ∧ padicValRat 2 V=((Scale.chosen s*Scale.k s*(Scale.a s+1):ℕ):ℤ) ∧
      Scale.chosen s*Scale.k s*(Scale.a s+1)<Scale.width s p:=by
  let P:=Scale.chosen s;let a:=Scale.a s;let k:=Scale.k s;let j:=Scale.j s
  let V:=∑β:Table s,sourceValue ℚ s p β
  have same:V=NativeMersenne.total ℚ j (origin a) (rootPoint a) (evenBank P j a) (oddBank P a):=by
    dsimp only [V];simp only [packet_formula]
    calc _=∑i,tableValue ℚ j (origin a) (rootPoint a) (evenBank P j a) (oddBank P a) i:=Equiv.sum_comp (orderIndex s) _
         _=_:=same_subtable ..
  have large:a+2≤k:=(Scale.scaled s).2.1
  have kk:0<k:=by omega
  have odd_ (b:Fin P) (i:Fin k):Odd (gap (rootPoint a) (evenBank P j a b i)):=by
    refine ⟨i.val,even_row a i.val (Scale.pos_a s) ?_⟩
    have h:2*k≤2^a:=(Scale.scaled s).2.2.2;have hi:=i.isLt;omega
  obtain ⟨nz,v⟩:=total_order j (origin a) (rootPoint a) (evenBank P j a) (oddBank P a) odd_ kk
  have fee:3*P*k^2<Scale.width s p:=Scale.fits s p
  have f:=Nat.mul_le_mul_left (P*k) (show a+1≤k by omega)
  change V≠0 ∧ padicValRat 2 V=_ ∧ _
  rw [same];exact ⟨nz,v,by change P*k*(a+1)<_;nlinarith only [fee,f,Nat.zero_le (P*k^2)]⟩

end Paper7.NativeMersenne.GraphFirst
#print axioms Paper7.NativeMersenne.GraphFirst.sum_order
