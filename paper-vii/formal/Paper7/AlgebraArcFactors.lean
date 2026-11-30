import Paper7.AlgebraSwitchRank

/-! Arbitrary numerical factors depending on physical permission
subsets really restrict to the two sides of each supplied cut. All
unused permissions, including zero arcs, keep their original source
defaults. The ascribed endpoint deficit is derived from the chosen
physical arcs. -/

namespace Paper7.ArcFactors
open HCSwitch MixedDraw AnalysisSplit SwitchRank SeparatedRank Finset
open scoped Classical BigOperators

variable {I V Q K:Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Field K]
  (S:Blocks I V) (pick:I→Bool→Fin 3) (C:Q→Arc V→Bool)

def owner (b:Bool) (q:Q) (i:I) := C q (directed S i (b,pick i b))
noncomputable def input (δ x y:I→Bool) (e:Arc V) := decide (enabled S pick (signs δ x y) e.1 e.2)

def rp (q:Q) (δ:I→Bool) := part (firstOwn (owner S pick C false) (owner S pick C true) δ q)
def cp (q:Q) (δ:I→Bool) := part (lastOwn (owner S pick C false) (owner S pick C true) δ q)

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem coordinate (q:Q) (δ:I→Bool) (h:Bool) (i:I) :
    C q (directed S i (h,pick i h))=if h=!(δ i) then firstOwn (owner S pick C false) (owner S pick C true) δ q i
      else lastOwn (owner S pick C false) (owner S pick C true) δ q i := by
  cases eh:h <;> cases ed:δ i <;> simp [firstOwn,lastOwn,owner,ed]

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem input_local (q:Q) (δ:I→Bool) (side:Bool) (e:Arc V) (he:C q e=side)
    (x y x' y':I→Bool)
    (hx:∀i,firstOwn (owner S pick C false) (owner S pick C true) δ q i=side→x i=x' i)
    (hy:∀i,lastOwn (owner S pick C false) (owner S pick C true) δ q i=side→y i=y' i) :
    input S pick δ x y e=input S pick δ x' y' e := by
  have equal (i:I) (h:Bool) (atEdge:e=directed S i (h,pick i h)) :
      signs δ x y i h=signs δ x' y' i h := by
    have z:=(coordinate S pick C q δ h i).symm.trans ((congrArg (C q) atEdge).symm.trans he)
    by_cases sw:h=!(δ i)
    · simp only [if_pos sw] at z;simpa only [signs,if_pos sw] using hx i z
    · simp only [if_neg sw] at z;simpa only [signs,if_neg sw] using congrArg (!·) (hy i z)
  unfold input
  apply decide_eq_decide.mpr
  apply and_congr_right;intro _
  apply forall_congr';intro i;apply forall_congr';intro h
  exact imp_congr_right (fun p=>by rw [equal i h p])

structure Term (C:Q→Arc V→Bool) (K:Type) where
  coordinate : Q
  coeff : K
  onCut : ({e:Arc V // C coordinate e=true}→Bool)→K
  offCut : ({e:Arc V // C coordinate e=false}→Bool)→K

def value (t:Term C K) (a:Arc V→Bool) :=
  t.coeff*t.onCut (fun e=>a e.val)*t.offCut (fun e=>a e.val)

private def fill (s:Finset I) (x:s→Bool) (i:I) := if hi:i∈s then x ⟨i,hi⟩ else false

noncomputable def restrictTerm (δ:I→Bool) (t:Term C K) : CutTerm I K where
  rowPart:=rp S pick C t.coordinate δ
  colPart:=cp S pick C t.coordinate δ
  coeff:=t.coeff
  onCut x y:=t.onCut (fun e=>input S pick δ (fill _ x) (fill _ y) e.val)
  offCut x y:=t.offCut (fun e=>input S pick δ (fill _ x) (fill _ y) e.val)

omit [Fintype V] [DecidableEq V] in
theorem restricted (δ x y:I→Bool) (t:Term C K) :
    (restrictTerm S pick C δ t).matrix x y=value C t (input S pick δ x y) := by
  let r:=rp S pick C t.coordinate δ
  let c:=cp S pick C t.coordinate δ
  let patched (s:Finset I) (a:I→Bool):=fill s (CutTerm.restrict s a)
  have patch (s:Finset I) (a:I→Bool) (i:I) (hi:i∈s):patched s a i=a i:=by simp [patched,fill,CutTerm.restrict,hi]
  have on:(fun e:{e //C t.coordinate e=true}=>input S pick δ (patched r x) (patched c y) e.val)=
      (fun e=>input S pick δ x y e.val):=by
    funext e;apply input_local S pick C t.coordinate δ true e.val e.property
    · intro i hi;exact patch r x i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    · intro i hi;exact patch c y i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  have off:(fun e:{e //C t.coordinate e=false}=>input S pick δ (patched rᶜ x) (patched cᶜ y) e.val)=
      (fun e=>input S pick δ x y e.val):=by
    funext e;apply input_local S pick C t.coordinate δ false e.val e.property
    · intro i hi;apply patch;apply mem_compl.mpr;intro mem;exact Bool.noConfusion (hi.symm.trans (mem_filter.mp mem).2)
    · intro i hi;apply patch;apply mem_compl.mpr;intro mem;exact Bool.noConfusion (hi.symm.trans (mem_filter.mp mem).2)
  exact congrArg₂ (fun p q=>t.coeff*t.onCut p*t.offCut q) on off

#print axioms input_local
#print axioms restricted
end Paper7.ArcFactors
