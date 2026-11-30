import Paper7.AlgebraPermissionExposedFirstFit

/-! Each of the two wires receives the next free ordinal in its
selected class. The successive prefix loads strictly separate distinct
occurrences, including two wires with identical owner labels. -/
namespace Paper7.PermissionExposedFirstFit
variable {q:ℕ} [NeZero q]

def owner (e:Pair q) (b:Bool):Fin q:=if b then e.2 else e.1
def offset (e:Pair q) (b:Bool):ℕ:=if b ∧ e.1=e.2 then 1 else 0
def ordinal (R:ℕ) (es:ℕ→Pair q) (n:ℕ) (b:Bool):ℕ:=
  state R es n (owner (es n) b) (color R es n)+offset (es n) b

omit [NeZero q] in
theorem offset_lt (e:Pair q) (b:Bool):offset e b<charge e (owner e b):=by
  cases b <;> by_cases h:e.1=e.2 <;> simp_all [offset,charge,owner,eq_comm]

theorem state_mono (R:ℕ) (es:ℕ→Pair q) (r c:Fin q):Monotone (fun n=>state R es n r c):=by
  apply monotone_nat_of_le_succ
  intro n
  change state R es n r c≤state R es n r c+_
  exact Nat.le_add_right ..

theorem before_next (R:ℕ) (es:ℕ→Pair q) (n:ℕ) (b:Bool):
    ordinal R es n b<state R es (n+1) (owner (es n) b) (color R es n):=by
  change _<put _ (es n) (color R es n) _ (color R es n)
  simp only [put,ordinal,Nat.add_lt_add_iff_left]
  exact offset_lt _ _

theorem ordered (R:ℕ) (es:ℕ→Pair q) {i j:ℕ} (h:i<j) (a b:Bool)
    (hr:owner (es i) a=owner (es j) b) (hc:color R es i=color R es j):
    ordinal R es i a<ordinal R es j b:=by
  have lower:=before_next R es i a
  rw [hr,hc] at lower
  exact lower.trans_le (((state_mono R es _ _) h).trans (Nat.le_add_right ..))

omit [NeZero q] in
theorem same_time (e:Pair q) (a b:Bool) (ho:owner e a=owner e b)
    (hr:offset e a=offset e b):a=b:=by
  cases a <;> cases b <;> simp_all [owner,offset,eq_comm]

theorem injective (R:ℕ) (es:ℕ→Pair q):Function.Injective (fun x:ℕ×Bool=>
    (owner (es x.1) x.2,color R es x.1,ordinal R es x.1 x.2)):=by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  have hr:owner (es i) a=owner (es j) b:=congrArg Prod.fst eq
  have hc:color R es i=color R es j:=congrArg (fun x=>x.2.1) eq
  have hn:ordinal R es i a=ordinal R es j b:=congrArg (fun x=>x.2.2) eq
  rcases lt_trichotomy i j with lt|same|gt
  · exact False.elim ((ordered R es lt a b hr hc).ne hn)
  · subst j
    have ho:offset (es i) a=offset (es i) b:=by
      simp only [ordinal,hr,Nat.add_right_inj] at hn
      exact hn
    exact Prod.ext rfl (same_time _ _ _ hr ho)
  · exact False.elim ((ordered R es gt b a hr.symm hc.symm).ne hn.symm)

theorem ordinal_lt (R B n:ℕ) (es:ℕ→Pair q) (b:Bool)
    (room:B+B<(R-1)*q) (sparse:∀r,mass es (n+1) r≤B):ordinal R es n b<R:=
  (before_next R es n b).trans_le (capacity R B es (n+1) room sparse _ _)

#print axioms injective
#print axioms ordinal_lt
end Paper7.PermissionExposedFirstFit
