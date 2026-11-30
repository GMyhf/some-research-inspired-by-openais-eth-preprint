import Paper7.AlgebraPermissionAdaptivePrice

/-! Multiply each actual source term by its exact branch indicator on the
chosen subcube. Local extensions may take arbitrary values off their own
branch. The resulting charge counts selector rank times local scalar rank. -/
namespace Paper7.PermissionBranchProducts

open Finset CopyCuts PermissionJointPrice PermissionSubcubeFactors PermissionAdaptiveWitness
  PermissionBundleFrame PermissionProbeTranscript
open scoped Classical BigOperators

variable {N K:ℕ} {Q B O L R F T:Type} {C:Q→Port N K→Bool}
  [Field L] [Fintype T] [DecidableEq B]

structure Factor (C:Q→Port N K→Bool) (q:Q) (L:Type) where
  coeff:L
  left:Side C q true→L
  right:Side C q false→L

def Factor.value {q:Q} (a:Factor C q L) (x:Port N K→Bool) :=
  a.coeff*a.left (fun p=>x p.val)*a.right (fun p=>x p.val)

def scalar {q:Q} (a b:Factor C q L) : Term C L where
  atCut:=q
  scale:=a.coeff*b.coeff
  yes x:=a.left x*b.left x
  no y:=a.right y*b.right y

theorem product {q:Q} (a b:Factor C q L) (x:Port N K→Bool) :
    work C (scalar a b) x=a.value x*b.value x := by unfold scalar work Factor.value;ring

structure Piece (C:Q→Port N K→Bool) (B L:Type) where
  branch:B
  cut:Q
  rank:ℕ
  width:ℕ
  selector:Fin rank→Factor C cut L
  locals:Fin width→Factor C cut L
  value:(Port N K→Bool)→L

variable (parts:T→Piece C B L) (m:Q→ℕ)

abbrev Index := (t:T)×(Fin (parts t).rank×Fin (parts t).width)

def term (t:Index parts) := scalar ((parts t.1).selector t.2.1) ((parts t.1).locals t.2.2)

def total := ∑t,(↑((parts t).rank*(parts t).width):ℚ)*(1/(2:ℚ)^m (parts t).cut)

omit [DecidableEq B] in
theorem price : (∑i:Index parts,1/(2:ℚ)^m (term parts i).atCut)=total parts m := by
  rw [Fintype.sum_sigma]
  unfold total
  apply sum_congr rfl
  intro t _
  simp only [term,scalar,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]

variable (branch:(Port N K→Bool)→B)

def chosen (x:Port N K→Bool) : L :=
  ∑t,if (parts t).branch=branch x then (parts t).value x else 0

theorem assembled (x:Port N K→Bool)
    (indicator:∀t,(∑j,((parts t).selector j).value x)=if (parts t).branch=branch x then 1 else 0)
    (local_:∀t,(parts t).branch=branch x → (∑j,((parts t).locals j).value x)=(parts t).value x) :
    (∑i:Index parts,work C (term parts i) x)=chosen parts branch x := by
  rw [Fintype.sum_sigma]
  unfold chosen
  apply sum_congr rfl
  intro t _
  simp only [term,product,Fintype.sum_prod_type,←mul_sum,←sum_mul]
  rw [indicator]
  split
  · rename_i eq
    rw [one_mul,local_ t eq]
  · rw [zero_mul]

variable {P:Program (Edge N) K O} {hist:Frame (Edge N) K×O} {root:Fin N}
  (w:Choice P hist root C m)
  (indicator:∀b t,(∑j,((parts t).selector j).value (w.cube.inputs b))=
    if (parts t).branch=branch (w.cube.inputs b) then 1 else 0)
  (local_:∀b t,(parts t).branch=branch (w.cube.inputs b) →
    (∑j,((parts t).locals j).value (w.cube.inputs b))=(parts t).value (w.cube.inputs b))

include indicator local_ in
theorem original [CommRing R] [Field F] (φ:R→+*L) (ψ:R→+*F) (inj:Function.Injective φ)
    (out:(Port N K→Bool)→R) (exact_:∀b,φ (out (w.cube.inputs b))=chosen parts branch (w.cube.inputs b)) :
    ((2:F)=0 → (∀b,ψ (out (w.cube.inputs b))=(countCNF root (w.cube.inputs b):F)) → 1≤total parts m) ∧
    ((∀b,countCNF root (w.cube.inputs b)≤1 → ψ (out (w.cube.inputs b))=(countCNF root (w.cube.inputs b):F)) →
      (w.kept.card.choose (w.kept.card/2):ℚ)/2^w.kept.card≤total parts m) := by
  have check := PermissionSubcubeFactors.original w.cube w.orientation m w.margin root w.models φ ψ inj out (term parts)
    (fun b=>(exact_ b).trans (assembled parts branch _ (indicator b) (local_ b)).symm) (PermissionAdaptivePrice.width w)
  simpa only [price,Fintype.card_coe] using check

theorem integral (A:T→Piece C B ℚ)
    (ind:∀b t,(∑j,((A t).selector j).value (w.cube.inputs b))=
      if (A t).branch=branch (w.cube.inputs b) then 1 else 0)
    (loc:∀b t,(A t).branch=branch (w.cube.inputs b) →
      (∑j,((A t).locals j).value (w.cube.inputs b))=(A t).value (w.cube.inputs b))
    (out:(Port N K→Bool)→ℤ) (recovery:∀b,∃e:ℤ,chosen A branch (w.cube.inputs b)=(out (w.cube.inputs b):ℚ)+2*e) :
    ((∀b,(out (w.cube.inputs b):ZMod 2)=(countCNF root (w.cube.inputs b):ZMod 2)) → 1≤total A m) ∧
    ((∀b,countCNF root (w.cube.inputs b)≤1 → (out (w.cube.inputs b):ZMod 2)=(countCNF root (w.cube.inputs b):ZMod 2)) →
      (w.kept.card.choose (w.kept.card/2):ℚ)/2^w.kept.card≤total A m) := by
  let z (x:Port N K→Bool) : ℤ := ⌊chosen A branch x⌋
  have two : (2:ZMod 2)=0 := by decide
  have actual (b) : (z (w.cube.inputs b):ℚ)=chosen A branch (w.cube.inputs b) ∧
      (z (w.cube.inputs b):ZMod 2)=(out (w.cube.inputs b):ZMod 2) := by
    obtain ⟨e,eq⟩:=recovery b
    let x:=w.cube.inputs b
    have a : chosen A branch x=((out x+2*e:ℤ):ℚ) := by push_cast;exact eq
    have val : z x=out x+2*e := by simp only [z,a,Int.floor_intCast]
    exact ⟨(congrArg (fun t:ℤ=>(t:ℚ)) val).trans a.symm,by change (z x:ZMod 2)=(out x:ZMod 2);rw [val];simp [two]⟩
  have h:=original A m branch w ind loc (Int.castRingHom ℚ) (Int.castRingHom (ZMod 2)) Int.cast_injective z (fun b=>(actual b).1)
  exact ⟨fun corr=>h.1 two (fun b=>(actual b).2.trans (corr b)),
    fun corr=>h.2 (fun b pr=>(actual b).2.trans (corr b pr))⟩

#print axioms assembled
#print axioms original
#print axioms integral
end Paper7.PermissionBranchProducts
