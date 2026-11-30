import Paper7.WordMultiTapeCounterAssembly

/-! The structured assembler also admits an executable binary program
counter. Its control width is the ceiling base-two logarithm of the
number of instruction labels including the unique terminal label. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Compact

def bits (c : Stmt Z k) := Nat.clog 2 (c.size+1)
def label (c : Stmt Z k) (j : ℕ) : Fin (2^bits c) := Fin.ofNat _ j

def program (c : Stmt Z k) : Program (Fin (2^bits c)) Z k :=
  fun p=>if p.val<c.size then fetch (label c) c 0 c.size p.val else .halt

theorem inside (c : Stmt Z k) (j : ℕ) (h : j≤c.size) : (label c j).val=j := by
  have cap : c.size+1≤2^bits c:=Nat.le_pow_clog (by decide) _
  exact Nat.mod_eq_of_lt (by omega)

theorem assembled (c : Stmt Z k) : Installed (program c) (label c) c 0 c.size := by
  apply located
  intro j low
  simp only [Nat.zero_add,program,inside c j low.le,if_pos low]

theorem halt (c : Stmt Z k) : program c (label c c.size)=.halt:=by simp [program,inside]

def target (c : Stmt Z k) (digits : Z→Fin (b+1)→Bool) (blank : Z) : Compiler (Fin (2^bits c)) Z (bits c) b :=
  ⟨control _,digits,blank⟩

theorem ordinary {c : Stmt Z k} {s t : Store Z k} (digits : Z→Fin (b+1)→Bool) (blank : Z) (h : Does c s n t) :
    let A:=target c digits blank
    let P:=program c
    let C:=run (machine A P) (frame A P (s.atPC (label c 0))) n
    C=frame A P (t.atPC (label c c.size)) ∧ (machine A P).table[code (read C)]=none := by
  dsimp only
  rw [execute,sound h _ _ _ _ (assembled c)]
  refine ⟨rfl,?_⟩
  rw [table]
  change (if stopped (program c (label c c.size)) then _ else _)=_
  rw [halt]
  rfl

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Compact
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Compact.ordinary
