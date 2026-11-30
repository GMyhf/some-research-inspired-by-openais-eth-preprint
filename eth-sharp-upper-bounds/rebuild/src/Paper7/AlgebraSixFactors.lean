import Paper7.AlgebraWordFactors
import Paper7.AlgebraGroupTerms
import Paper7.AlgebraDecisionMinor

/-! Restricting arbitrary numerical functions of original source owners
on the real six-switch CNF, with independent widths at each route. -/

namespace Paper7.SixFactors
open Finset WordRestriction SwitchRank SeparatedRank AnalysisSplit CopyCuts
open scoped Classical BigOperators
variable {N k K u:ℕ} {Q T A R F L:Type} [DecidableEq A] [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype T] [CommRing R] [Field F] [Field L]
variable (s:WordRestriction.Source N k K u A) (C:Q→Port N K→Bool)

def owner (v:Bool) (q:Q) (b:Fin k):Bool:=C q (pin s (b,v))
noncomputable def input (δ x y:Fin k→Bool):Port N K→Bool:=assignment s (SwitchRank.signs δ x y)

omit [DecidableEq A] [Fintype Q] [DecidableEq Q] [Nonempty Q] in
theorem position (q:Q) (δ:Fin k→Bool) (v:Bool) (b:Fin k):
    C q (pin s (b,v))=if v=!(δ b) then firstOwn (owner s C false) (owner s C true) δ q b
      else lastOwn (owner s C false) (owner s C true) δ q b:=by
  cases v <;> cases h:δ b <;> simp [owner,firstOwn,lastOwn,h]

omit [Fintype Q] [DecidableEq Q] [Nonempty Q] in
omit [DecidableEq A] in
theorem localizes (q:Q) (δ:Fin k→Bool) (side:Bool) (p:Port N K) (hp:C q p=side) (x y x' y':Fin k→Bool)
    (hx:∀i,firstOwn (owner s C false) (owner s C true) δ q i=side→x i=x' i)
    (hy:∀i,lastOwn (owner s C false) (owner s C true) δ q i=side→y i=y' i):
    input s δ x y p=input s δ x' y' p:=by
  by_cases marked:∃i,p=pin s i
  · obtain ⟨⟨b,v⟩,rfl⟩:=marked
    unfold input;rw [live_value,live_value]
    have po:=(position s C q δ v b).symm.trans hp
    by_cases e:v=!(δ b)
    · simp only [if_pos e] at po;simpa only [SwitchRank.signs,if_pos e] using hx b po
    · simp only [if_neg e] at po;simpa only [SwitchRank.signs,if_neg e] using congrArg (!·) (hy b po)
  · exact frozen s _ _ _ (fun i he=>marked ⟨i,he⟩)

def rp (q:Q) (δ:Fin k→Bool):=part (firstOwn (owner s C false) (owner s C true) δ q)
def cp (q:Q) (δ:Fin k→Bool):=part (lastOwn (owner s C false) (owner s C true) δ q)
private def fill (t:Finset (Fin k)) (x:t→Bool) (i:Fin k):=if h:i∈t then x ⟨i,h⟩ else false

noncomputable def restrictTerm (δ:Fin k→Bool) (t:Term C L):CutTerm (Fin k) L where
  rowPart:=rp s C t.atCut δ
  colPart:=cp s C t.atCut δ
  coeff:=t.scale
  onCut x y:=t.yes (fun p=>input s δ (fill _ x) (fill _ y) p.val)
  offCut x y:=t.no (fun p=>input s δ (fill _ x) (fill _ y) p.val)

omit [Fintype Q] [DecidableEq Q] [Nonempty Q] in
omit [DecidableEq A] in
theorem restricted (δ x y:Fin k→Bool) (t:Term C L):
    (restrictTerm s C δ t).matrix x y=work C t (input s δ x y):=by
  let r:=rp s C t.atCut δ
  let c:=cp s C t.atCut δ
  let patched(t:Finset (Fin k))(a:Fin k→Bool):=fill t (CutTerm.restrict t a)
  have patch(t:Finset (Fin k))(a:Fin k→Bool)(i:Fin k)(hi:i∈t):patched t a i=a i:=by simp [patched,fill,CutTerm.restrict,hi]
  have go(side:Bool)(a b:Finset (Fin k))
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

variable {C} (δ:Fin k→Bool) (m:Q→ℕ)
  (good:∀q,(m q:ℚ)≤|BangCore.dot (vec (owner s C false) (owner s C true) q) (BangCore.bitSign ∘ δ)|)

include good in
omit [DecidableEq A] in
omit [Fintype Q] [DecidableEq Q] [Nonempty Q] [Field L] in
theorem prices (terms:T→Term C L):
    (∑t,2^(Fintype.card (Fin k)-(restrictTerm s C δ (terms t)).imbalance))≤∑t,2^(k-m (terms t).atCut):=by
  apply sum_le_sum;intro t _
  have ineq:=SwitchRank.deficit (owner s C false) (owner s C true) δ (terms t).atCut _ (good _) (restrictTerm s C δ (terms t)) rfl rfl
  rw [Fintype.card_fin];exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left ineq k)

variable (root:Fin N) (hN:2≤N) (φ:R→+*L) (ψ:R→+*F) (inj:Function.Injective φ)
  (O:(Port N K→Bool)→R) (terms:T→Term C L) (sum:∀x,φ (O x)=∑t,work C (terms t) x)

include sum in
omit [Fintype Q] [DecidableEq Q] [Nonempty Q] in
omit [DecidableEq A] in
private theorem matrices:(φ.mapMatrix (fun x y=>O (input s δ x y)))=∑t,(restrictTerm s C δ (terms t)).matrix:=by
  ext x y;change φ (O (input s δ x y))=_;rw [sum,Matrix.sum_apply];exact sum_congr rfl (fun t _=>(restricted s C δ x y _).symm)

include good hN inj sum in
omit [DecidableEq A] [Fintype Q] [DecidableEq Q] [Nonempty Q] in
theorem count (two:(2:F)=0) (recovery:∀x,ψ (O x)=(countCNF root x:F)):
    2^k≤∑t,2^(k-m (terms t).atCut):=by
  let W:Matrix (Fin k→Bool) (Fin k→Bool) R:=fun x y=>O (input s δ x y)
  have e(x y):ψ (W x y)=((∏b,((SwitchRank.signs δ x y b false).toNat+(SwitchRank.signs δ x y b true).toNat):ℕ):F):=
    (recovery _).trans (congrArg (fun z:ℕ=>(z:F)) (SixSwitch.ordinary s.representative root hN s.fit s.labels _))
  have rank:=integral_rank φ ψ inj two δ W e
  have decomp:=matrices s δ φ O terms sum
  rw [Fintype.card_fin] at rank
  calc
    _=(φ.mapMatrix W).rank:=rank.symm
    _≤_:= (decomp ▸ separated_rank_sum (fun t=>restrictTerm s C δ (terms t))).trans (prices s δ m good terms)

include good hN inj sum in
omit [DecidableEq A] [Fintype Q] [DecidableEq Q] [Nonempty Q] in
theorem decision (promise:∀x,countCNF root x≤1→ψ (O x)=(countCNF root x:F)):
    k.choose (k/2)≤∑t,2^(k-m (terms t).atCut):=by
  let W:Matrix (Fin k→Bool) (Fin k→Bool) R:=fun x y=>O (input s δ x y)
  have agrees(x y:DecisionMinor.Slice (Fin k) (k/2)):ψ (W (DecisionMinor.bits x) (DecisionMinor.bits y))=
      (DecisionMinor.number δ (DecisionMinor.bits x) (DecisionMinor.bits y):F):=by
    let z:=input s δ (DecisionMinor.bits x) (DecisionMinor.bits y)
    have e:countCNF root z=DecisionMinor.number δ (DecisionMinor.bits x) (DecisionMinor.bits y):=SixSwitch.ordinary s.representative root hN s.fit s.labels _
    have small:countCNF root z≤1:=by rw [e,DecisionMinor.identity];split <;> omega
    exact (promise z small).trans (congrArg (fun n:ℕ=>(n:F)) e)
  have price:=DecisionMinor.price φ ψ inj δ (k/2) W (fun t=>restrictTerm s C δ (terms t)) agrees (matrices s δ φ O terms sum)
  rw [Fintype.card_fin] at price
  exact price.trans (by simpa only [Fintype.card_fin] using prices s δ m good terms)

#print axioms localizes
#print axioms restricted
#print axioms count
#print axioms decision
end Paper7.SixFactors
