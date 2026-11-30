import Paper7.FinitePrecisionJetCircuit

/-! All low-digit control, including the value of any payload chosen by
the control, is frozen on equal low input words. The actual selected
arithmetic path is returned and independently re-executes legally. -/

namespace Paper7.LowControl

open SharedCircuit
open RationalCircuit (Gate Trace)

inductive Code (I A L B : Type*) : ℕ → Type _ where
  | stop {n : ℕ} (port : Fin n) : Code I A L B n
  | step {n : ℕ} (op : Gate I A n) (rest : Code I A L B (n+1)) : Code I A L B n
  | branch {n : ℕ} (observe : (I→L)→(Fin n→L)→B) (next : B→Code I A L B n) : Code I A L B n

variable {I A S L B : Type*} [CommRing A] [CommRing S] [CommRing L]

noncomputable def execute (φ : A→+*S) (ψ : S→+*L) (x : I→A) :
    {n : ℕ}→Code I A L B n→Program (Gate I A) n→(Fin n→S)→Option (Trace I A × S)
  | n,.stop i,p,v => some (⟨n,p,i⟩,v i)
  | _,.step op rest,p,v =>
    match UnitCircuit.value φ x op v with
    | none => none
    | some y => execute φ ψ x rest (.push p op) (Fin.cases y v)
  | _,.branch observe next,p,v => execute φ ψ x (next (observe (ψ ∘ φ ∘ x) (ψ ∘ v))) p v

noncomputable def run (φ : A→+*S) (ψ : S→+*L) (x : I→A) (code : Code I A L B 0) :=
  execute φ ψ x code .empty Fin.elim0

private theorem map_inverse (ψ : S→+*L) (a : S) (ha : IsUnit a) :
    ψ (Ring.inverse a)=Ring.inverse (ψ a) := by
  have hL := Ring.inverse_mul_cancel (ψ a) (ha.map ψ)
  have hR := congrArg ψ (Ring.mul_inverse_cancel a ha)
  rw [map_mul,map_one] at hR
  calc
    _ = (Ring.inverse (ψ a)*ψ a)*ψ (Ring.inverse a) := by rw [hL,one_mul]
    _ = _ := by rw [mul_assoc,hR,mul_one]

theorem value_low (φ : A→+*S) (ψ : S→+*L) {x x' : I→A} {n : ℕ}
    (hx : ψ ∘ φ ∘ x = ψ ∘ φ ∘ x') (v v' : Fin n→S) (hv : ψ ∘ v=ψ ∘ v')
    (op : Gate I A n) (y y' : S)
    (hy : UnitCircuit.value φ x op v = some y) (hy' : UnitCircuit.value φ x' op v'=some y') :
    ψ y=ψ y' := by
  have hraw (i : I) : ψ (φ (x i))=ψ (φ (x' i)) := congrFun hx i
  have hold (i : Fin n) : ψ (v i)=ψ (v' i) := congrFun hv i
  cases op with
  | input i =>
    simp only [UnitCircuit.value,Option.some.injEq] at hy hy'
    rw [←hy,←hy',hraw]
  | constant c =>
    have e1 : φ c=y := by simpa only [UnitCircuit.value,Option.some.injEq] using hy
    have e2 : φ c=y' := by simpa only [UnitCircuit.value,Option.some.injEq] using hy'
    rw [←e1,←e2]
  | add i j =>
    simp only [UnitCircuit.value,Option.some.injEq] at hy hy'
    rw [←hy,←hy',map_add,map_add,hold i,hold j]
  | sub i j =>
    simp only [UnitCircuit.value,Option.some.injEq] at hy hy'
    rw [←hy,←hy',map_sub,map_sub,hold i,hold j]
  | mul i j =>
    simp only [UnitCircuit.value,Option.some.injEq] at hy hy'
    rw [←hy,←hy',map_mul,map_mul,hold i,hold j]
  | div i j =>
    have h1 : IsUnit (v j) := by by_contra hz; simp [UnitCircuit.value,hz] at hy
    have h2 : IsUnit (v' j) := by by_contra hz; simp [UnitCircuit.value,hz] at hy'
    simp only [UnitCircuit.value,if_pos h1,Option.some.injEq] at hy
    simp only [UnitCircuit.value,if_pos h2,Option.some.injEq] at hy'
    rw [←hy,←hy',map_mul,map_mul,map_inverse ψ _ h1,map_inverse ψ _ h2,hold i,hold j]

theorem execute_trace (φ : A→+*S) (ψ : S→+*L) (x : I→A) {n : ℕ}
    (code : Code I A L B n) (p : Program (Gate I A) n) (v : Fin n→S)
    (hp : UnitCircuit.evaluate φ x p=some v) (t : Trace I A) (y : S)
    (h : execute φ ψ x code p v=some (t,y)) : UnitCircuit.run φ t x=some y := by
  induction code with
  | stop i =>
    have e : (⟨_,p,i⟩,v i)=(t,y) := Option.some.inj h
    cases e
    simp [UnitCircuit.run,hp]
  | step op rest ih =>
    cases he : UnitCircuit.value φ x op v with
    | none => simp [execute,he] at h
    | some z =>
      apply ih (.push p op) (Fin.cases z v)
      · simp [UnitCircuit.evaluate,hp,he]
      · simpa [execute,he] using h
  | branch observe next ih => exact ih _ p v hp h

/-- Two actual successful executions return the very same arithmetic DAG,
including literal constants, taken branches, register references, and length. -/
theorem execute_common (φ : A→+*S) (ψ : S→+*L) {x x' : I→A}
    (hx : ψ ∘ φ ∘ x=ψ ∘ φ ∘ x') {n : ℕ} (code : Code I A L B n) (p : Program (Gate I A) n)
    (v v' : Fin n→S) (hv : ψ ∘ v=ψ ∘ v') (t t' : Trace I A) (y y' : S)
    (h : execute φ ψ x code p v=some (t,y)) (h' : execute φ ψ x' code p v'=some (t',y')) :
    t=t' ∧ ψ y=ψ y' := by
  induction code with
  | stop i =>
    have e : (⟨_,p,i⟩,v i)=(t,y) := Option.some.inj h
    have e' : (⟨_,p,i⟩,v' i)=(t',y') := Option.some.inj h'
    cases e
    cases e'
    exact ⟨rfl,congrFun hv i⟩
  | step op rest ih =>
    cases he : UnitCircuit.value φ x op v with
    | none => simp [execute,he] at h
    | some w =>
      cases he' : UnitCircuit.value φ x' op v' with
      | none => simp [execute,he'] at h'
      | some w' =>
        apply ih (.push p op) (Fin.cases w v) (Fin.cases w' v')
        · funext i
          exact Fin.cases (value_low φ ψ hx v v' hv op w w' he he') (fun j => congrFun hv j) i
        · simpa [execute,he] using h
        · simpa [execute,he'] using h'
  | branch observe next ih =>
    simp only [execute] at h h'
    rw [hx,hv] at h
    exact ih _ p v v' hv h h'

theorem run_common (φ : A→+*S) (ψ : S→+*L) {x x' : I→A}
    (hx : ψ ∘ φ ∘ x=ψ ∘ φ ∘ x') (code : Code I A L B 0) (t t' : Trace I A) (y y' : S)
    (h : run φ ψ x code=some (t,y)) (h' : run φ ψ x' code=some (t',y')) :
    t=t' ∧ UnitCircuit.run φ t x'=some y' := by
  obtain ⟨e,_⟩ := execute_common φ ψ hx code .empty Fin.elim0 Fin.elim0 rfl t t' y y' h h'
  exact ⟨e,e ▸ execute_trace φ ψ x' code .empty Fin.elim0 rfl t' y' h'⟩

#print axioms execute_trace
#print axioms execute_common
#print axioms run_common

end Paper7.LowControl
