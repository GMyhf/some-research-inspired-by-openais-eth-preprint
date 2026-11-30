import Paper7.QuadraticVerifierPhysicalReadback

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Layout

def endAt (go_ : ℕ→Bool):ℕ→ℕ→ℕ
  | 0,p=>p
  | n+1,p=>if go_ p then endAt go_ n (p+1) else p

theorem end_spec (g : ℕ→Bool) (n p : ℕ):let a:=endAt g n p
    p≤a ∧ a≤p+n ∧ (a=p+n ∨ g a=false) ∧ ∀j,p≤j→j<a→g j=true:=by
  induction n generalizing p with
  | zero=>exact ⟨le_rfl,le_rfl,Or.inl rfl,fun _ l h=>False.elim (h.not_ge l)⟩
  | succ n ih=>
    cases bit:g p with
    | false=>
      simp only [endAt,bit,Bool.false_eq_true,if_false]
      exact ⟨le_rfl,by omega,Or.inr trivial,fun _ l h=>False.elim (h.not_ge l)⟩
    | true=>
      obtain ⟨lo,hi,last,all_⟩:=ih (p+1)
      simp only [endAt,bit,if_true]
      refine ⟨by omega,by omega,?_,?_⟩
      · exact last.imp (fun eq=>by omega) id
      · intro j min_ lt_;by_cases eq:j=p
        · exact eq ▸ bit
        · exact all_ j (by omega) lt_

theorem end_iff (g : ℕ→Bool) (N j : ℕ) (within:j≤N):
    ((j=N ∨ g j=false) ∧ ∀i,i<j→g i=true) ↔ j=endAt g N 0:=by
  obtain ⟨_,high,last,previous⟩:=end_spec g N 0
  rw [Nat.zero_add] at high last
  constructor
  · rintro ⟨self,before⟩
    rcases lt_trichotomy j (endAt g N 0) with lt_|eq|gt
    · rcases self with self|self
      · omega
      · have pre:=previous j (Nat.zero_le _) lt_;simp [self] at pre
    · exact eq
    · rcases last with last|no
      · omega
      · have val:=before _ gt;simp [no] at val
  · rintro rfl;exact ⟨last,fun i hi=>previous i (Nat.zero_le _) hi⟩

def running (m : ℤ→Bool) (n s p : ℕ):=m (flags n s p)
def rejected (m : ℤ→Bool) (n s p : ℕ):=running m n s p || m (flags n s p+1:ℕ)
def actualStage (m : ℤ→Bool) (n s : ℕ):=endAt (running m n s) n 0

theorem final_read (m : ℤ→Bool) (G s n p : ℕ) (G_:p+n=G):
    let q:=endAt (running m G s) n p
    readFile m G s n p=if rejected m G s q then none else some (G-q,readRows m G s q (G-q)):=by
  induction n generalizing p with
  | zero=>
    have d:G-p=0:=by omega
    change (if m (flags G s p) then none else if m (flags G s p+1:ℕ) then none else _) = _
    simp only [endAt,rejected,running,d];cases m (flags G s p) <;>rfl
  | succ n ih=>
    cases flag:running m G s p with
    | false=>
      have low:G-p=n+1:=by omega
      change (if running m G s p then _ else if m (flags G s p+1:ℕ) then none else _)=_
      simp only [endAt,flag,Bool.false_eq_true,if_false,rejected,Bool.false_or,low]
    | true=>
      change (if running m G s p then _ else _)=_
      simpa only [endAt,flag,if_true] using ih (p+1) (by omega)

end Paper7.QuadraticVerifier.RankReduction.Physical.Layout
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Layout.final_read

