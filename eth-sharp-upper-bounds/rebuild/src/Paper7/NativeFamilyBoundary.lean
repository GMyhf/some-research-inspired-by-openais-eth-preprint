import Paper7.NativeFamilySeed

/-! The actual family boot state has a finite support bound, and no
part of its initial finite control depends on a private tape value. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family

theorem boot_register (F : Family k) (v : Fin k→ℕ) (m m' : ℤ→Bool) :
    (F.boot v m).register=(F.boot v m').register:=rfl

theorem boot_blank (F : Family k) (v : Fin k→ℕ) (m : ℤ→Bool) (L : ℕ)
    (bound : ∀i,v i≤L) (blank : ∀z,z<0 ∨ (L:ℤ)≤z → m z=false)
    (i : Fin (k+F.recordPrinter.scratch+5)) (z : ℤ) (j : Fin 8)
    (outside : z<0 ∨ (L:ℤ)≤z) : (F.boot v m).tape i z j=false := by
  rw [boot_tape]
  split
  next h=>
    split
    · have value:=bound ⟨i.val,h⟩
      unfold UnaryLoader.bit
      apply decide_eq_false
      omega
    · rfl
  · split
    · exact blank z outside
    · rfl

#print axioms boot_blank
end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family
