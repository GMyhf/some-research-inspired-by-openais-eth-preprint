import Paper7.AlgebraSixFactors
import Paper7.AlgebraTwoPrices

/-! Lift physical separated products through any actual Boolean subcube
with frozen unmarked signs. Terminal equalities and promise accuracy are
required only on that subcube. -/

namespace Paper7.PermissionSubcubeFactors

open Finset SwitchRank SeparatedRank AnalysisSplit CopyCuts
open scoped Classical BigOperators

structure Cube (I E : Type) where
  pin : I×Bool→E
  inputs : (I→Bool→Bool)→E→Bool
  live : ∀ b (p:I×Bool),inputs b (pin p)=b p.1 p.2
  frozen : ∀ x y p,(∀i,pin i≠p)→inputs x p=inputs y p

variable {N K : ℕ} {I Q T R F L : Type} [Fintype I] [DecidableEq I] [Fintype T]
  [CommRing R] [Field F] [Field L] (s:Cube I (Port N K)) (C:Q→Port N K→Bool)

def owner (v:Bool) (q:Q) (b:I):Bool:=C q (s.pin (b,v))
noncomputable def input (δ x y:I→Bool):Port N K→Bool:=s.inputs (SwitchRank.signs δ x y)

omit [Fintype I] [DecidableEq I] in
theorem position (q:Q) (δ:I→Bool) (v:Bool) (b:I):
    C q (s.pin (b,v))=if v=!(δ b) then firstOwn (owner s C false) (owner s C true) δ q b
      else lastOwn (owner s C false) (owner s C true) δ q b:=by
  cases v <;> cases h:δ b <;> simp [owner,firstOwn,lastOwn,h]

omit [DecidableEq I] in
theorem localizes (q:Q) (δ:I→Bool) (side:Bool) (p:Port N K) (hp:C q p=side) (x y x' y':I→Bool)
    (hx:∀i,firstOwn (owner s C false) (owner s C true) δ q i=side→x i=x' i)
    (hy:∀i,lastOwn (owner s C false) (owner s C true) δ q i=side→y i=y' i):
    input s δ x y p=input s δ x' y' p:=by
  by_cases marked:∃i,p=s.pin i
  · obtain ⟨⟨b,v⟩,rfl⟩:=marked
    unfold input;rw [s.live,s.live]
    have po:=(position s C q δ v b).symm.trans hp
    by_cases e:v=!(δ b)
    · simp only [if_pos e] at po;simpa only [SwitchRank.signs,if_pos e] using hx b po
    · simp only [if_neg e] at po;simpa only [SwitchRank.signs,if_neg e] using congrArg (!·) (hy b po)
  · exact s.frozen _ _ _ (fun i he=>marked ⟨i,he.symm⟩)

def rp (q:Q) (δ:I→Bool):=part (firstOwn (owner s C false) (owner s C true) δ q)
def cp (q:Q) (δ:I→Bool):=part (lastOwn (owner s C false) (owner s C true) δ q)
private def fill (t:Finset (I)) (x:t→Bool) (i:I):=if h:i∈t then x ⟨i,h⟩ else false

noncomputable def restrictTerm (δ:I→Bool) (t:Term C L):CutTerm (I) L where
  rowPart:=rp s C t.atCut δ
  colPart:=cp s C t.atCut δ
  coeff:=t.scale
  onCut x y:=t.yes (fun p=>input s δ (fill _ x) (fill _ y) p.val)
  offCut x y:=t.no (fun p=>input s δ (fill _ x) (fill _ y) p.val)

theorem restricted (δ x y:I→Bool) (t:Term C L):
    (restrictTerm s C δ t).matrix x y=work C t (input s δ x y):=by
  let r:=rp s C t.atCut δ
  let c:=cp s C t.atCut δ
  let patched(t:Finset (I))(a:I→Bool):=fill t (CutTerm.restrict t a)
  have patch(t:Finset (I))(a:I→Bool)(i:I)(hi:i∈t):patched t a i=a i:=by simp [patched,fill,CutTerm.restrict,hi]
  have go(side:Bool)(a b:Finset (I))
      (ha:∀i,firstOwn (owner s C false) (owner s C true) δ t.atCut i=side→i∈a)
      (hb:∀i,lastOwn (owner s C false) (owner s C true) δ t.atCut i=side→i∈b):
      (fun p:{p //C t.atCut p=side}=>input s δ (patched a x) (patched b y) p.val)=fun p=>input s δ x y p.val:=by
    funext p;apply localizes s C t.atCut δ side p.val p.property
    · exact fun i hi=>patch a x i (ha i hi)
    · exact fun i hi=>patch b y i (hb i hi)
  have on:=go true r c (fun _ hi=>mem_filter.mpr ⟨mem_univ _,hi⟩) (fun _ hi=>mem_filter.mpr ⟨mem_univ _,hi⟩)
  have off:=go false rᶜ cᶜ
    (fun _ hi=>mem_compl.mpr (fun h=>Bool.noConfusion (hi.symm.trans (mem_filter.mp h).2)))
    (fun _ hi=>mem_compl.mpr (fun h=>Bool.noConfusion (hi.symm.trans (mem_filter.mp h).2)))
  exact congrArg₂ (fun p q=>t.scale*t.yes p*t.no q) on off

variable {C} (δ:I→Bool) (m:Q→ℕ)
  (good:∀q,(m q:ℚ)≤|BangCore.dot (vec (owner s C false) (owner s C true) q) (BangCore.bitSign ∘ δ)|)

include good in
omit [Field L] in
theorem prices (terms:T→Term C L):
    (∑t,2^(Fintype.card I-(restrictTerm s C δ (terms t)).imbalance))≤∑t,2^(Fintype.card I-m (terms t).atCut):=by
  apply sum_le_sum;intro t _
  have h := SwitchRank.deficit (owner s C false) (owner s C true) δ (terms t).atCut _ (good _) (restrictTerm s C δ (terms t)) rfl rfl
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left h _)

variable (root:Fin N) (models:∀b,countCNF root (s.inputs b)=∏i,((b i false).toNat+(b i true).toNat))
  (φ:R→+*L) (ψ:R→+*F) (inj:Function.Injective φ)
  (O:(Port N K→Bool)→R) (terms:T→Term C L) (row:∀b,φ (O (s.inputs b))=∑t,work C (terms t) (s.inputs b))

include row in
private theorem matrices : φ.mapMatrix (fun x y=>O (input s δ x y))=∑t,(restrictTerm s C δ (terms t)).matrix := by
  ext x y
  change φ (O (s.inputs (SwitchRank.signs δ x y)))=_
  rw [row,Matrix.sum_apply]
  exact sum_congr rfl (fun t _=>(restricted s C δ x y _).symm)

include models good inj row in
theorem original (width:∀q,m q≤Fintype.card I) :
    (((2:F)=0) → (∀b,ψ (O (s.inputs b))=(countCNF root (s.inputs b):F)) →
      1≤∑t,1/(2:ℚ)^m (terms t).atCut) ∧
    ((∀b,countCNF root (s.inputs b)≤1 → ψ (O (s.inputs b))=(countCNF root (s.inputs b):F)) →
      ((Fintype.card I).choose (Fintype.card I/2):ℚ)/2^(Fintype.card I) ≤∑t,1/(2:ℚ)^m (terms t).atCut) := by
  let k:=Fintype.card I
  let W:Matrix (I→Bool) (I→Bool) R:=fun x y=>O (input s δ x y)
  have decomp := matrices s δ φ O terms row
  have cost := prices s δ m good terms
  constructor
  · intro two correct
    have corr (x y) : ψ (W x y) = ((∏i,((signs δ x y i false).toNat+(signs δ x y i true).toNat):ℕ):F) :=
      (correct _).trans (congrArg (fun z:ℕ=>(z:F)) (models _))
    have rank := integral_rank φ ψ inj two δ W corr
    apply TwoPrices.rank_one k (fun t=>m (terms t).atCut) (fun t=>width _)
    exact rank.symm.le.trans ((decomp ▸ separated_rank_sum (fun t=>restrictTerm s C δ (terms t))).trans cost)
  · intro correct
    have agrees (x y : DecisionMinor.Slice I (k/2)) :
        ψ (W (DecisionMinor.bits x) (DecisionMinor.bits y))=(DecisionMinor.number δ (DecisionMinor.bits x) (DecisionMinor.bits y):F) := by
      let b:=signs δ (DecisionMinor.bits x) (DecisionMinor.bits y)
      have e : countCNF root (s.inputs b)=DecisionMinor.number δ (DecisionMinor.bits x) (DecisionMinor.bits y) := models b
      have small : countCNF root (s.inputs b)≤1 := by rw [e,DecisionMinor.identity];split <;> omega
      exact (correct b small).trans (congrArg (fun n:ℕ=>(n:F)) e)
    have price := DecisionMinor.price φ ψ inj δ (k/2) W (fun t=>restrictTerm s C δ (terms t)) agrees decomp
    exact TwoPrices.normalize (k.choose (k/2)) k (fun t=>m (terms t).atCut) (fun t=>width _) (price.trans cost)

#print axioms localizes
#print axioms restricted
#print axioms original
end Paper7.PermissionSubcubeFactors
