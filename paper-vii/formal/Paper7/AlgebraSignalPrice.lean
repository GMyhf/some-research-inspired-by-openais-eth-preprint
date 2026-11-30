import Paper7.AlgebraMaskTransform
import Paper7.AlgebraEuclideanNetwork

/-! At a fixed finite output placement, ordinary addition and matching-entry
multiplication follow from three external spectral properties by explicit
same-site linear maps. -/

namespace Paper7.SignalPrice

open Finset MaskRank
open scoped BigOperators

structure Axis where
  ix : Type
  finite : Fintype ix

instance (a : Axis) : Fintype a.ix := a.finite

abbrev Format (S : Type) := S → Axis
abbrev Labels {S : Type} (X : Format S) := (s : S) → (X s).ix
noncomputable instance labelsFinite {S : Type} [Fintype S] (X : Format S) : Fintype (Labels X) := by
  classical unfold Labels; infer_instance

abbrev Array {S : Type} (X : Format S) := Labels X → F₂

def pair (a b : Axis) : Axis := ⟨a.ix × b.ix,inferInstance⟩
def disjoint (a b : Axis) : Axis := ⟨a.ix ⊕ b.ix,inferInstance⟩
def trivial : Axis := ⟨Unit,inferInstance⟩

variable {S : Type} [Fintype S] {X Y Z : Format S}

noncomputable def localMap (f : ∀s,(X s).ix → (Y s).ix → F₂) (T : Array X) : Array Y := by
  classical exact fun y => ∑x,T x*∏s,f s (x s) (y s)

noncomputable def forward {A B : Type} [Fintype A] (f : A→B) (T : A→F₂) (b : B) : F₂ := by
  classical exact ∑ a, if f a=b then T a else 0

def tensor (T : Array X) (U : Array Y) : Array (fun s => pair (X s) (Y s)) :=
  fun z => T (fun s => (z s).1)*U (fun s => (z s).2)

noncomputable def direct (T : Array X) (U : Array Y) : Array (fun s => disjoint (X s) (Y s)) := by
  classical
  exact fun z =>
    forward (fun x s => Sum.inl (x s)) T z + forward (fun y s => Sum.inr (y s)) U z

private theorem prod_test [DecidableEq S] (P : S → Prop) [DecidablePred P] :
    (∏s,if P s then (1:F₂) else 0)=if ∀s,P s then 1 else 0 := by
  classical
  by_cases h : ∀s,P s
  · simp [h]
  · obtain ⟨s,hs⟩ := not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (mem_univ s) (if_neg hs)

theorem map_functions (f : ∀s,(X s).ix → (Y s).ix) (T : Array X) :
    (by classical exact localMap (fun s x y => if f s x=y then 1 else 0) T) =
      forward (fun x s => f s (x s)) T := by
  classical
  funext y
  unfold localMap forward
  apply sum_congr rfl
  intro x _
  rw [prod_test]
  by_cases h : (fun s => f s (x s))=y
  · have hh (s : S) := congrFun h s
    simp [hh]
  · have hh : ¬∀s,f s (x s)=y s := fun h' => h (funext h')
    simp [hh,h]

private theorem forward_comp {A B C : Type} [Fintype A] [Fintype B] (f : A→B) (g : B→C) (T : A→F₂) :
    forward g (forward f T)=forward (g ∘ f) T := by
  classical
  funext c
  simp only [forward]
  have dist (b : B) : (if g b=c then ∑a,if f a=b then T a else 0 else 0) =
      ∑a,if g b=c then (if f a=b then T a else 0) else 0 := by
    by_cases h : g b=c <;> simp [h]
  simp_rw [dist]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp 
  · intro b _ hn; simp [Ne.symm hn]
  · simp

private theorem forward_add {A B : Type} [Fintype A] (f : A→B) (T U : A→F₂) :
    forward f (T+U)=forward f T+forward f U := by
  classical
  funext b
  simp only [forward,Pi.add_apply,←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  split_ifs <;> simp

private theorem collapse (T U : Array X) :
    forward (fun z s => (z s).elim id id : Labels (fun s => disjoint (X s) (X s)) → Labels X)
      (direct T U)=T+U := by
  classical
  let out : Labels (fun s => disjoint (X s) (X s)) → Labels X := fun z s => (z s).elim id id
  let inj1 : Labels X → Labels (fun s => disjoint (X s) (X s)) := fun x s => .inl (x s)
  let inj2 : Labels X → Labels (fun s => disjoint (X s) (X s)) := fun x s => .inr (x s)
  change forward out (forward inj1 T + forward inj2 U)=_
  rw [forward_add,forward_comp,forward_comp]
  have id1 : out ∘ inj1=id := funext fun _ => rfl
  have id2 : out ∘ inj2=id := funext fun _ => rfl
  rw [id1,id2]
  have fwd (R : Array X) : forward id R=R := by
    funext y
    unfold forward
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ h; exact if_neg h
    · simp
  rw [fwd,fwd]

private theorem diagonal (T U : Array X) :
    (by classical exact localMap (fun s (z : (pair (X s) (X s)).ix) (i : (X s).ix) =>
      if z=(i,i) then 1 else 0) (tensor T U))=T*U := by
  classical
  funext y
  let diag : Labels (fun s => pair (X s) (X s)) := fun s => (y s,y s)
  change (∑z,tensor T U z*∏s,if z s=(y s,y s) then 1 else 0)=T y*U y
  rw [Finset.sum_eq_single diag]
  · simp [diag,tensor]
  · intro z _ hz
    rw [prod_test,if_neg (fun he => hz (funext he)),mul_zero]
  · simp

/-- The external Euclidean spectral point at one fixed finite site set.
Products and disjoint local blocks are exact, and only sitewise linear
restrictions are assumed. Its unit is the trivial-format nonzero scalar. -/
structure Spectral (S : Type) [Fintype S] where
  value : (X : Format S) → Array X → ℝ
  nonneg : ∀ X T,0≤value X T
  zero : ∀ X,value X 0=0
  unit : value (fun _ => trivial) (fun _ => 1)=1
  restrict : ∀ {X Y : Format S} (f : ∀s,(X s).ix → (Y s).ix → F₂) (T : Array X),
    value Y (localMap f T)≤value X T
  product : ∀ {X Y : Format S} (T : Array X) (U : Array Y),
    value _ (tensor T U)=value _ T*value _ U
  blocks : ∀ {X Y : Format S} (T : Array X) (U : Array Y),
    value _ (direct T U)=value _ T+value _ U

theorem ordinary (P : Spectral S) (T U : Array X) : P.value X (T+U)≤P.value X T+P.value X U := by
  classical
  let f (s : S) (a : (disjoint (X s) (X s)).ix) : (X s).ix := a.elim id id
  have h := P.restrict (fun s a b => if f s a=b then 1 else 0) (direct T U)
  rw [map_functions,P.blocks] at h
  dsimp only [f] at h
  rw [collapse] at h
  exact h

theorem matching (P : Spectral S) (T U : Array X) : P.value X (T*U)≤P.value X T*P.value X U := by
  classical
  have h := P.restrict (fun s (z : (pair (X s) (X s)).ix) (i : (X s).ix) =>
    if z=(i,i) then 1 else 0) (tensor T U)
  rwa [diagonal,P.product] at h

theorem ones (P : Spectral S) (X : Format S) : P.value X 1≤1 := by
  classical
  let T : Array (fun _ : S => trivial) := fun _ => 1
  have h := P.restrict (Y:=X) (fun _ _ _ => 1) T
  have ht : localMap (Y:=X) (fun _ _ _ => 1) T=1 := by
    funext z
    simp [localMap,T,trivial,Labels]
  rw [ht] at h
  exact h.trans_eq P.unit

theorem sum_bound (P : Spectral S) {I : Type} (U : Finset I) (T : I → Array X) :
    P.value X (∑i∈U,T i)≤∑i∈U,P.value X (T i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [P.zero]
  | insert a U ha ih => rw [sum_insert ha,sum_insert ha]; exact (ordinary P _ _).trans (add_le_add_left ih _)

theorem product_bound (P : Spectral S) {I : Type} (U : Finset I) (T : I → Array X) :
    P.value X (∏i∈U,T i)≤∏i∈U,P.value X (T i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using ones P X
  | insert a U ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact (matching P _ _).trans (mul_le_mul_of_nonneg_left ih (P.nonneg _ _))

#print axioms ordinary
#print axioms matching
#print axioms sum_bound
#print axioms product_bound

end Paper7.SignalPrice
