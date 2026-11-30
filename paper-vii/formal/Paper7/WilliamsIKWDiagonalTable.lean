import Paper7.WilliamsIKWHardSource

/-! The diagonal picks a first missing response pattern on B+1 actual inputs from
at most 2^B padded descriptions. Its eventual lower bound holds at every large
length, so it can contradict infinitely-often advised simulations. -/
noncomputable section
namespace Paper7.WilliamsIKW.Diagonal
open WilliamsHierarchy WilliamsTableau WilliamsCertificate NativeDfsControl.Files CircuitLanguages
open CircuitLanguages.Preparation CircuitEncoding ReductionLanguages FiniteThreshold Filter
def limit (d n:ℕ):ℕ:=(n+1)^d
def bytes (n g:ℕ):ℕ:=2*((n+1)+(g*(6+2*(n+g+3))+4*(n+g+3)+1))+1
def width (d n:ℕ):ℕ:=bytes n (limit d n)
theorem cap (n d:ℕ) (C:Circuit (Fin n)) (small:C.gates≤limit d n):
    2*(ExplicitFile.word C).length+1≤width d n:=by
  unfold width bytes
  apply Nat.add_le_add_right (Nat.mul_le_mul_left 2 ((code_size n C).trans _)) 1
  gcongr
theorem enough (d:ℕ):∀ᶠn:ℕ in atTop,width d n+1≤2^n:=by
  have p:PolyBound (fun n=>width d n+1):=by
    unfold width bytes limit
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  simpa only [Nat.div_one] using poly_floor p (J:=1) (by decide)
def atInput (f:Word→Word) (n B:ℕ) (c:Fin (2^B)) (j:Fin (B+1)):Bool:=
  Evaluator.value (f (Code.field B c.val)) (Code.field n j.val)
def pattern (f:Word→Word) (n B:ℕ) (c:Fin (2^B)):Fin (2^(B+1)):=⟨number (atInput f n B c),number_lt _⟩
def absent (f:Word→Word) (n B:ℕ) (i:Fin (2^(B+1))):Prop:=∀c,pattern f n B c≠i
def options (f:Word→Word) (n B:ℕ):Finset (Fin (2^(B+1))):=Finset.univ.filter (fun i=>@decide _ (Classical.propDecidable (absent f n B i)))
theorem any (f:Word→Word) (n B:ℕ):(options f n B).Nonempty:=by
  classical
  by_contra empty
  have onto:Function.Surjective (pattern f n B):=by
    intro i;by_contra! missed
    exact empty ⟨i,by simpa [options,absent] using missed⟩
  have size_:=Fintype.card_le_of_surjective _ onto
  simp only [Fintype.card_fin] at size_;exact (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self B)).not_ge size_
def selected (f:Word→Word) (n B:ℕ):Fin (2^(B+1)) := (options f n B).min' (any f n B)
theorem first (f:Word→Word) (n B:ℕ):absent f n B (selected f n B) ∧
    ∀i:Fin (2^(B+1)),i.val<(selected f n B).val→¬absent f n B i:=by
  classical
  have mem:=Finset.min'_mem _ (any f n B);refine ⟨by simpa [options,selected] using mem,?_⟩
  intro i low gap
  have hit:i∈options f n B:=by simpa [options] using gap
  exact low.not_ge (Finset.min'_le _ _ hit)
theorem misses (f:Word→Word) (n B:ℕ) (i:Fin (2^(B+1))):
    absent f n B i ↔ ∀c,∃j,atInput f n B c j≠digits (B+1) i.val j:=by
  classical
  constructor
  · intro miss c;by_contra! same;apply miss c;apply Fin.ext
    exact (congrArg number (funext same)).trans (number_digits _ _ i.isLt)
  · rintro all_ c eq_;obtain ⟨j,ne⟩:=all_ c
    apply ne;apply congrFun _ j;apply number_injective;rw [number_digits _ _ i.isLt]
    exact congrArg Fin.val eq_
theorem represented (f:Word→Word) (decode:∀a b,f (NativeDfsControl.Files.pair a b)=a) (n d:ℕ)
    (C:Circuit (Fin n)) (small:C.gates≤limit d n):
    ∃c:Fin (2^(width d n)),∀j:Fin (width d n+1),atInput f n (width d n) c j=C.eval (digits n j.val):=by
  let B:=width d n
  obtain ⟨v,ok⟩:=packet f (ExplicitFile.word C) decode B (cap n d C small)
  let c:Fin (2^B):=⟨number v,number_lt v⟩
  have e:digits B c.val=v:=number_injective _ (number_digits _ _ (number_lt v))
  refine ⟨c,?_⟩;intro j;unfold atInput Code.field
  rw [e,ok];exact Evaluator.correct _ _
end Paper7.WilliamsIKW.Diagonal
#print axioms Paper7.WilliamsIKW.Diagonal.misses
#print axioms Paper7.WilliamsIKW.Diagonal.represented
