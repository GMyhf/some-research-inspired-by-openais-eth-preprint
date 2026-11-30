import Paper7.FourCloneMomentClearedCoefficient

/-! The sign-independent 10M ceiling is applied to the actual
joint coefficient, counting every old variable and shifted column
once over all groups in the completed product. -/
noncomputable section
namespace Paper7.FourCloneMoment.ProbeDerivative
open FinitePrecision NativeNetwork NativePackets NativeTiles ModeLabels NativeCauchy MarkedRows
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3) (σ:V→Bool)
  {a B r:ℕ} (F:Packing (CNF.network G reg ℚ σ) a B) (O:Ownership F 0 r) (s:Symbols B r)
  (live:0<a) (room:1<a) (pr:Printed O.tiles s) (sep:Routing.separate F) (k:Fin B) (u:Tile 0)
  (apart:src s k u≠dst s k u)
theorem masses {r:ℕ} (v:Fin r→ℕ) (x y:Fin r) (ne:x≠y):
    v y*(v x*∏j∈(Finset.univ.erase y).erase x,v j)=∏j,v j:=by
  rw [Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩),
    Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
include pr sep apart room in
theorem height (b:ℕ) (ord:b+1≤2^a) (vol:B*2^a≤3*Fintype.card (CNF.Wire G))
    (wide:129024*(NativePhysicalSlots.Packing.classes a)^2≤Fintype.card (CNF.Wire G)):
    cleared G reg σ F O s live k u b≤2^(8*Fintype.card (CNF.Wire G)):=by
  let M:=Fintype.card (CNF.Wire G);let L:=2^a;let c:=(Kernel.binomial a).natAbs;let den:=U O.tiles s live k u b
  let Z:=CNF.baseNat G reg σ F O;let x:=src s k u;let y:=dst s k u
  let cost:=den*c*(2*L)*2^b*(1+2*c)
  have cpos:0<c:=Int.natAbs_pos.mpr (Kernel.binomial_sign a).ne
  have row (i:rows_ O.tiles s k u):rowAmount G reg σ F O s live k u b i≤cost*Z y:=by
    have tcap:= (magnitude_real G reg σ F O s live pr y sep k i).2.2
    have bound:MarkedRows.magnitude (Trow G reg σ F O s k u i)≤(1+2*c)*Z y:=tcap.trans (Nat.mul_le_mul_right _ (by omega))
    change (den/_)*c*2^(a+1)*2^b*MarkedRows.magnitude (Trow G reg σ F O s k u i)≤_
    rw [pow_succ' 2 a]
    apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right c (Nat.div_le_self ..)))) bound).trans_eq
    dsimp only [cost,L];ring
  have sum_:(∑i,rowAmount G reg σ F O s live k u b i)≤L*(cost*Z y):=by
    calc _≤∑_i:rows_ O.tiles s k u,cost*Z y:=Finset.sum_le_sum (fun i _=>row i)
         _≤_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id];exact Nat.mul_le_mul_right _ (row_count O.tiles s k u)
  let rest:=∏h∈(Finset.univ.erase y).erase x,Z h
  have prod_:Z y*(Z x*rest)=∏j,Z j:=masses Z x y apart
  have bound:cleared G reg σ F O s live k u b≤(∏g,Z g)*ClearedSize.extra L b den c:=by
    unfold cleared
    apply (Nat.mul_le_mul sum_ (Nat.mul_le_mul_right rest (CNF.moment_fit G reg σ F O s live k u b))).trans_eq
    rw [←prod_];unfold cost ClearedSize.extra;ring
  apply bound.trans ((Nat.mul_le_mul_right _ (CNF.combined G reg σ F O)).trans _)
  exact ClearedSize.complete M L B b den c vol (Kernel.binomial_size a) ord (den_bounds O.tiles s live room pr k u apart b ord).2.2
    (ClearedSize.original_error a _ wide)
end Paper7.FourCloneMoment.ProbeDerivative
#print axioms Paper7.FourCloneMoment.ProbeDerivative.height
