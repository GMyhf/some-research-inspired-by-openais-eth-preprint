import Paper7.NativeFamilyGuardTemplate

/-! Fixed row programs depend only on the addressed finite memory
window and leave every cell beyond that window unchanged. -/
namespace Paper7.NativeFamilyMemory
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

theorem congr_below (cap:ℕ) (rs:List Row) (m ref_:ℤ→Bool)
    (inside:Inside cap rs) (same:∀j:ℕ,j<cap → m j=ref_ j):
    ∀j:ℕ,j<cap → rows 0 m rs j=rows 0 ref_ rs j:=by
  induction rs generalizing m ref_ with
  | nil=>exact same
  | cons r rs ih=>
    have one:=inside r List.mem_cons_self
    have rest:Inside cap rs:=fun t ht=>inside t (List.mem_cons_of_mem r ht)
    exact ih (writeRow 0 m r) (writeRow 0 ref_ r) rest
      (NativeFamilyGuard.write_agrees cap r m ref_ one same)

theorem after (cap:ℕ) (rs:List Row) (m:ℤ→Bool) (inside:Inside cap rs)
    (j:ℕ) (hj:cap≤j):rows 0 m rs j=m j:=by
  induction rs generalizing m with
  | nil=>rfl
  | cons r rs ih=>
    have one:=inside r List.mem_cons_self
    have rest:Inside cap rs:=fun t ht=>inside t (List.mem_cons_of_mem r ht)
    exact (ih (writeRow 0 m r) rest).trans (other_write m r j (by omega))

theorem weaken {cap bound:ℕ} {rs:List Row} (inside:Inside cap rs) (le_:cap≤bound):Inside bound rs:=by
  intro r hr
  have h:=inside r hr
  omega

#print axioms congr_below
#print axioms after
end Paper7.NativeFamilyMemory
