import Paper7.NativeFamilyBoundary
import Paper7.NativeBinaryPrefixSeed

/-! A literal-by-literal finite Boolean tableau seed for the actual
family machine boot. Public program bytes and unary parameters are
constants; each original private bit is the corresponding input literal. -/
set_option maxRecDepth 10000
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family
open NativeBinary

def inputSeed (F : Family k) (v : Fin k→ℕ) (pre : List Bool) (n L : ℕ)
    (i : Fin (k+F.recordPrinter.scratch+5)) (c : Fin L) (j : Fin 8) : Seed n:=
  if h:i.val<k then .inr (if j=Fin.last 7 then UnaryLoader.bit (v ⟨i.val,h⟩) c.val else false)
  else if i.val=k+F.recordPrinter.scratch+3 ∧ j=0 then prefixSeed pre n c.val else .inr false

def start (F : Family k) (v : Fin k→ℕ) (pre : List Bool) (n L : ℕ) :=
  Start.mk (m:=n) (u:=L) (B:=8) (F.boot v (fun _=>false)).register (fun _=>false) (inputSeed F v pre n L)

theorem input_seed_value (F : Family k) (v : Fin k→ℕ) (pre : List Bool) (n L : ℕ)
    (x : Fin n→Bool) (i : Fin (k+F.recordPrinter.scratch+5)) (c : Fin L) (j : Fin 8) :
    seedValue x (inputSeed F v pre n L i c j)=
      (F.boot v (memory (pre++List.ofFn x))).tape i c.val j := by
  rw [boot_tape]
  unfold inputSeed
  split
  next h=>rfl
  next h=>
    split
    · exact prefix_seed_value pre n c.val x
    · rfl

theorem start_value (F : Family k) (v : Fin k→ℕ) (pre : List Bool) (n L : ℕ)
    (bound : ∀i,v i≤L) (fits : pre.length+n≤L) (x : Fin n→Bool) :
    WordSimulation.MultiTape.initial (F.start v pre n L) x=F.boot v (memory (pre++List.ofFn x)) := by
  have blank (z : ℤ) (h : z<0 ∨ (L:ℤ)≤z) : memory (pre++List.ofFn x) z=false:=by
    apply memory_blank
    simp only [List.length_append,List.length_ofFn]
    omega
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,(boot_heads F v (memory (pre++List.ofFn x))).symm,?_⟩
  funext i z j
  change seedValue x (initialCell (F.start v pre n L) i z j)=_
  by_cases negative : z<0
  · rw [initialCell,if_pos negative]
    exact (boot_blank F v _ L bound blank i z j (Or.inl negative)).symm
  · rw [initialCell,if_neg negative]
    by_cases inside : z.toNat<L
    · rw [dif_pos inside]
      change seedValue x (inputSeed F v pre n L i ⟨z.toNat,inside⟩ j)=_
      rw [input_seed_value]
      rw [show (z.toNat:ℤ)=z from by omega]
      rfl
    · rw [dif_neg inside]
      exact (boot_blank F v _ L bound blank i z j (Or.inr (by omega))).symm

#print axioms start_value
end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family
