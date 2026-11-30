import Paper7.FinitePrecisionErrorBinaryTrace

/-! Longest paths in the actual public-shift DAG. A missing demand denotes
a wire that cannot reach the chosen output. The edge relation reads the
record's original parent indices. The backward recurrence merges uses by
maximum and adds a shift exponent on its numerator edge only. -/

namespace Paper7.NumericalPrecision.PublicPaths
open SharedCircuit BinaryTrace
variable {I : Type} {n : ℕ}

def edge (g : Op I n) (u : Fin n) : Option ℕ :=
  match g with
  | .input _ | .constant _ => none
  | .ring _ i j => if u=i ∨ u=j then some 0 else none
  | .shift i s => if u=i then some s else none

def Path : {n : ℕ} → Program (Op I) n → Fin n → Fin n → ℕ → Prop
  | _,.empty,i,_,_ => i.elim0
  | _,.push p g,i,j,s =>
    Fin.cases (Fin.cases (s=0) (fun _ => False) j)
      (fun u => Fin.cases (∃v a b,Path p u v a ∧ edge g v=some b ∧ s=a+b)
        (fun v => Path p u v s) j) i

theorem path_refl (p : Program (Op I) n) (i : Fin n) : Path p i i 0 := by
  induction p with
  | empty => exact i.elim0
  | push p g ih => exact Fin.cases rfl (fun u => ih u) i

def joined : Option ℕ → Option ℕ → Option ℕ
  | none,b => b
  | a,none => a
  | some a,some b => some (max a b)

def addLive : Option ℕ → Option ℕ → Option ℕ
  | some d,some r => some (d+r)
  | _,_ => none

def Allows (a : Option ℕ) (t : ℕ) : Prop := ∃r,a=some r ∧ t≤r

theorem allows_joined (a b : Option ℕ) (t : ℕ) :
    Allows (joined a b) t ↔ Allows a t ∨ Allows b t := by
  cases a <;> cases b <;> simp [Allows,joined]

theorem allows_plus (a b : Option ℕ) (t : ℕ) :
    Allows (addLive a b) t ↔ ∃d r,a=some d ∧ Allows b r ∧ t≤d+r := by
  cases a with
  | none => simp [Allows,addLive]
  | some d =>
    cases b with
    | none => simp [Allows,addLive]
    | some q =>
      constructor
      · rintro ⟨v,eq,le⟩
        have value : d+q=v := Option.some.inj eq
        exact ⟨d,q,rfl,⟨q,rfl,le_rfl⟩,by omega⟩
      · rintro ⟨b,r,eq,⟨v,qeq,le⟩,h⟩
        cases eq
        cases qeq
        exact ⟨d+q,rfl,by omega⟩

def transfer (g : Op I n) (desired : Fin (n+1) → Option ℕ) (u : Fin n) : Option ℕ :=
  joined (desired u.succ) (addLive (edge g u) (desired 0))

def sweep : {n : ℕ} → Program (Op I) n → (Fin n → Option ℕ) → Fin n → Option ℕ
  | _,.empty,_ => Fin.elim0
  | _,.push p g,desired => Fin.cases (desired 0) (sweep p (transfer g desired))

def Reaches (p : Program (Op I) n) (desired : Fin n → Option ℕ) (u : Fin n) (t : ℕ) : Prop :=
  ∃v s r,Path p u v s ∧ Allows (desired v) r ∧ t≤s+r

theorem reaches_new (p : Program (Op I) n) (g : Op I n) (desired : Fin (n+1) → Option ℕ) (t : ℕ) :
    Reaches (.push p g) desired 0 t ↔ Allows (desired 0) t := by
  constructor
  · rintro ⟨v,s,r,path,live,le⟩
    refine Fin.cases (fun (h : Path (.push p g) 0 0 s) (a : Allows (desired 0) r) => ?_)
      (fun j (h : Path (.push p g) 0 j.succ s) _ => False.elim h) v path live
    change s=0 at h
    obtain ⟨b,ok,big⟩ := a
    exact ⟨b,ok,by omega⟩
  · intro h
    exact ⟨0,0,t,rfl,h,by omega⟩

theorem reaches_old (p : Program (Op I) n) (g : Op I n) (desired : Fin (n+1) → Option ℕ)
    (u : Fin n) (t : ℕ) :
    Reaches (.push p g) desired u.succ t ↔ Reaches p (transfer g desired) u t := by
  constructor
  · rintro ⟨v,s,r,path,live,le⟩
    refine Fin.cases (fun (h : Path (.push p g) u.succ 0 s) (a : Allows (desired 0) r) => ?_)
      (fun j (h : Path (.push p g) u.succ j.succ s) (a : Allows (desired j.succ) r) => ?_) v path live
    · obtain ⟨j,b,d,old,step,eq⟩ := h
      refine ⟨j,b,d+r,old,(allows_joined ..).mpr (Or.inr ((allows_plus ..).mpr ⟨d,r,step,a,le_rfl⟩)),?_⟩
      omega
    · exact ⟨j,s,r,h,(allows_joined ..).mpr (Or.inl a),le⟩
  · rintro ⟨j,s,r,path,live,le⟩
    rcases (allows_joined ..).mp live with old | child
    · exact ⟨j.succ,s,r,path,old,le⟩
    · obtain ⟨d,q,step,a,large⟩ := (allows_plus ..).mp child
      exact ⟨0,s+d,q,⟨j,s,d,path,step,rfl⟩,a,by omega⟩

theorem sweep_exact (p : Program (Op I) n) (desired : Fin n → Option ℕ) (u : Fin n) (t : ℕ) :
    Allows (sweep p desired u) t ↔ Reaches p desired u t := by
  induction p with
  | empty => exact u.elim0
  | push p g ih =>
    exact Fin.cases (reaches_new p g desired t).symm
      (fun j => (ih (transfer g desired) j).trans (reaches_old p g desired j t).symm) u

theorem sweep_base (p : Program (Op I) n) (desired : Fin n → Option ℕ) (u : Fin n) (r : ℕ)
    (h : Allows (desired u) r) : Allows (sweep p desired u) r :=
  (sweep_exact ..).mpr ⟨u,0,r,path_refl ..,h,by omega⟩

def seed (out u : Fin n) : Option ℕ := if u=out then some 0 else none

def longest (p : Program (Op I) n) (out : Fin n) := sweep p (seed out)

theorem longest_spec (p : Program (Op I) n) (out u : Fin n) (t : ℕ) :
    Allows (longest p out u) t ↔ ∃s,Path p u out s ∧ t≤s := by
  rw [longest,sweep_exact]
  constructor
  · rintro ⟨v,s,r,h,a,le⟩
    by_cases eq : v=out
    · subst v
      have zero : r=0 := by simpa [Allows,seed] using a
      exact ⟨s,h,by omega⟩
    · simp [Allows,seed,eq] at a
  · rintro ⟨s,h,le⟩
    exact ⟨out,s,0,h,⟨0,by simp [seed],le_rfl⟩,by omega⟩

theorem longest_none (p : Program (Op I) n) (out u : Fin n) :
    longest p out u=none ↔ ∀s,¬Path p u out s := by
  constructor
  · intro absent s path
    obtain ⟨k,h,_⟩ := (longest_spec p out u s).mpr ⟨s,path,le_rfl⟩
    rw [absent] at h
    contradiction
  · intro no
    cases h : longest p out u with
    | none => rfl
    | some k =>
      obtain ⟨s,real,_⟩ := (longest_spec p out u k).mp ⟨k,h,le_rfl⟩
      exact False.elim (no s real)

theorem longest_some (p : Program (Op I) n) (out u : Fin n) (k : ℕ) :
    longest p out u=some k ↔ Path p u out k ∧ ∀s,Path p u out s → s≤k := by
  constructor
  · intro h
    have upper (s : ℕ) (real : Path p u out s) : s≤k := by
      obtain ⟨q,qh,qle⟩ := (longest_spec p out u s).mpr ⟨s,real,le_rfl⟩
      rw [h,Option.some.injEq] at qh
      omega
    obtain ⟨s,real,large⟩ := (longest_spec p out u k).mp ⟨k,h,le_rfl⟩
    have eq : s=k := le_antisymm (upper s real) large
    exact ⟨eq ▸ real,upper⟩
  · rintro ⟨real,upper⟩
    obtain ⟨q,h,small⟩ := (longest_spec p out u k).mpr ⟨k,real,le_rfl⟩
    obtain ⟨s,rs,large⟩ := (longest_spec p out u q).mp ⟨q,h,le_rfl⟩
    have eq : q=k := le_antisymm (large.trans (upper s rs)) small
    exact h.trans (congrArg some eq)

end Paper7.NumericalPrecision.PublicPaths

#print axioms Paper7.NumericalPrecision.PublicPaths.sweep_exact
#print axioms Paper7.NumericalPrecision.PublicPaths.longest_none
#print axioms Paper7.NumericalPrecision.PublicPaths.longest_some
