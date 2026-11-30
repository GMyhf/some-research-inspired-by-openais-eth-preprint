import Paper7.AlgebraNativeInputWords
import Paper7.AlgebraNativeFrozenPrograms

/-! The entire fixed recursion is a typed coordinate program on the
original inputs. Legality of every exact quotient is proved from the
native congruence theorem, not supplied as a promise by the caller. -/

namespace Paper7.NativePrograms

open TruncatedProbeMenu NativeFinite NativeNetwork NativeShadow Finset
open scoped BigOperators

variable {S A B R K J X I : Type} [CommRing S] [CommRing A] [CommRing B]
  [CommRing R] [CommRing K] [Algebra ℚ R] [Algebra ℚ K]
  [Algebra Base B] [Fintype J]
  (b : Module.Basis J Base B) (raw : I→X→ℤ) (f : X→A→+*B)

omit [Fintype J] in
theorem keep_all {w v} (caps : List ℕ) (h : Coordinates b raw [] w v) :
    Coordinates b raw caps w v := by
  induction caps with
  | nil => exact h
  | cons c caps ih => exact keep b raw c ih

def Entries (N : Net A) : Prop :=
  ∀w,(∀v x,Coordinates b raw [] w (fun z=>NativeWords.reduce B w (f z (N.lval v x)))) ∧
      (∀v x,Coordinates b raw [] w (fun z=>NativeWords.reduce B w (f z (N.rval v x))))

theorem entry_leaf {N : Net A} (given : Entries b raw f N) (caps : List ℕ) (w : ℕ) :
    Coordinates b raw caps w (fun z=>Run.leafWord (NativeNetwork.revalue (f z) N) w) := by
  classical
  change Coordinates b raw caps w (fun z=>∑x : N.E→Bool,
    (∏v : N.V,NativeWords.reduce B w (f z (N.lval v x)))*
      ∏v : N.W,NativeWords.reduce B w (f z (N.rval v x)))
  apply NativePrograms.sum b raw Finset.univ
  intro x _
  apply NativePrograms.mul
  · apply NativePrograms.prod
    intro v _
    exact keep_all b raw caps ((given w).1 v x)
  · apply NativePrograms.prod
    intro v _
    exact keep_all b raw caps ((given w).2 v x)

variable (D : Order S A R) (D' : Order S B K)
  (compatible : ∀x,Compatible D D' (f x))

omit [Fintype J] in
include compatible in
theorem public_coefficient (caps : List ℕ) (w : ℕ) (v : S) :
    Coordinates b raw caps w (fun x=>NativeWords.reduce B w (f x (D.coeff v))) := by
  have eqn (x : X) : f x (D.coeff v)=D'.coeff v :=
    (congrArg (fun h : S→+*B=>h v) (compatible x).coefficients).symm
  simpa only [eqn] using constant b raw caps w (NativeWords.reduce B w (D'.coeff v))

omit [Fintype J] in
include compatible in
theorem entries_child {N : Net A} (given : Entries b raw f N) (G : Frozen S N)
    (p : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :
    Entries b raw f (G.child D p t j β g) := by
  intro w
  constructor
  · intro v x
    cases v with
    | inl v => exact (given w).1 v.val (rowEmbed G.F (G.views t) g ((bitView G.F (G.views t) g x).1))
    | inr v => exact (given w).2 v.val (colEmbed G.F (G.views t) g ((bitView G.F (G.views t) g x).2))
  · intro k x
    apply public_coefficient b raw f D D' compatible

end Paper7.NativePrograms

namespace Paper7.NativeShadow.Run

open TruncatedProbeMenu NativeFinite NativeNetwork NativePrograms
attribute [local instance] Classical.propDecidable

variable {S A B R K J X I : Type} [CommRing S] [CommRing A] [CommRing B]
  [CommRing R] [CommRing K] [Algebra ℚ R] [Algebra ℚ K]
  [Algebra Base B] [Fintype J]
  (b : Module.Basis J Base B) (raw : I→X→ℤ) (f : X→A→+*B)
  {D : Order S A R} (D' : Order S B K)
  (compatible : ∀x,Compatible D D' (f x)) (inj : Function.Injective D'.embed)
  {H p : ℕ} {N : Net A}

include compatible inj in
theorem input_program (T : Run D H p N) (given : Entries b raw f N)
    (w : ℕ) (pw : p+1 ≤ w) (c d : ℕ) (hc : poleMax T ≤ c) (hd : quotientDepth T ≤ d) :
    Coordinates b raw (List.replicate d c) w (fun x=>inputWords b D' (f x) T w) := by
  induction T generalizing w d with
  | leaf p N _ => exact entry_leaf b raw f given (List.replicate d c) w
  | active p N on G kids ih =>
    have own : G.poleBudget ≤ c := (le_max_left _ _).trans hc
    have kc (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :
        poleMax (kids t j β g) ≤ c :=
      (G.le_childrenSup p (fun t j β g=>poleMax (kids t j β g)) t j β g).trans
        ((le_max_right _ _).trans hc)
    cases d with
    | zero =>
      change 1+G.childrenSup p (fun t j β g=>quotientDepth (kids t j β g)) ≤ 0 at hd
      omega
    | succ d =>
      have kd (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :
          quotientDepth (kids t j β g) ≤ d := by
        have h := G.le_childrenSup p (fun t j β g=>quotientDepth (kids t j β g)) t j β g
        change 1+G.childrenSup p (fun t j β g=>quotientDepth (kids t j β g)) ≤ d+1 at hd
        omega
      have child (t : G.Point) (j : G.Probe) (β : G.Choice p t) (g : Fin 64) :=
        ih t j β g (entries_child b raw f D D' compatible given G p t j β g)
          (G.work p w t) (G.work_nominal p w t) d (kc t j β g) (kd t j β g)
      change Coordinates b raw (c::List.replicate d c) w
        (fun x=>(G.revalue (fun _=>0 : A→B)).finiteOutput D' b p w
          (fun t j β g=>inputWords b D' (f x) (kids t j β g) (G.work p w t)))
      apply (G.revalue (fun _=>0 : A→B)).return_program D' b raw _ child own
      intro x
      exact (input_safe b D' (f x) (compatible x) inj (.active p N on G kids) w pw).1.1

include compatible inj in
theorem original_input_program (T : Run D H p N) (given : Entries b raw f N) :
    Coordinates b raw (List.replicate (quotientDepth T) (poleMax T)) (p+1)
      (fun x=>inputWords b D' (f x) T (p+1)) ∧
    ∀x,inputLegal b D' (f x) T (p+1) ∧
      inputWords b D' (f x) T (p+1)=NativeWords.reduce B (p+1) (f x (contraction N)) :=
  ⟨input_program b raw f D' compatible inj T given (p+1) le_rfl _ _ le_rfl le_rfl,
    fun x=>input_root b D' (f x) (compatible x) inj T⟩

#print axioms input_program
#print axioms original_input_program

end Paper7.NativeShadow.Run
