import PhysicalGreedyCountMain
import PhysicalGreedySemantic

namespace ETHSharpOuter.PhysicalGreedy.Rounds
open Paper7 Paper7.NativeDfsControl
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.BinaryCode ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryTanner

theorem emitted_terminal_word {X : Type*} (n m B : ℕ) (hn : 0<n) (hm : 0<m) (hB : 0<B)
    (initial : Finset X) (vs : X → Fin m → Bool) (sat rw cw top : ℕ) (cnf basis : Word)
    (h : 0<(2*m)^(distanceDenom m B)) (hb : initial.card≤2^n)
    (code : ∀ x∈initial,IsCodeword (positiveRows m B hm hB) (vs x) ∧ vs x ≠ zeroWord)
    (sentinel : ∀ j<3*n,semanticScore h vs sat initial j 0<top) :
    keepScore (lastCount cw ((2*m)^(distanceDenom m B)) top (semanticScore h vs sat initial) (3*n))
       (configured n rw cw ((2*m)^(distanceDenom m B)) top cnf basis (semanticScore h vs sat initial) (3*n)) =
    keepScore (mask cw sat)
      ⟨[],mask rw 0,mask cw top,mask rw ((2*m)^(distanceDenom m B)),cnf,basis,
       encodeWinners rw (mathematicalWinners h vs sat initial (3*n))⟩ := by
  obtain ⟨history,answer⟩ := terminal_correct n m B hn hm hB initial vs sat rw top h hb code sentinel
  have finalcount : lastCount cw ((2*m)^(distanceDenom m B)) top (semanticScore h vs sat initial) (3*n) = mask cw sat := by
    rw [show 3*n=(3*n-1)+1 by omega]
    rw [lastCount,answer]
  rw [finalcount]
  simp only [configured,Nat.sub_self,tally,List.replicate_zero,history]

/-- No rounds on zero variables. Input carries its already determined bit:
whether the unique empty valuation satisfies the formula. The ordinary
printer pads that bit to the requested one-bit count and makes no score call. -/
theorem zero_variable_count :
    Prints (fun ok : Bool => [ok]) (fun ok => mask 1 ok.toNat) := by
  apply (copy (fun ok : Bool => [ok])).congr
  intro ok
  cases ok <;> decide

/-- Zero variables, on a decoded clause stream with no nonempty clause
possible: empty stream means the unique empty assignment satisfies. -/
theorem zero_variable_clause_wire :
    Prints (fun xs : Word => xs) (fun xs => [decide (xs.length=0)]) := by
  apply ((copy (fun xs : Word=>xs)).ifEmpty (constant (fun xs : Word=>xs) [true])
    (constant (fun xs : Word=>xs) [false])).congr
  intro xs
  by_cases q : xs.length=0 <;> simp [q]
theorem count_export {α : Type} (v : α → Word) (f : α → Frame) :
    Prints (fun x => keepScore (v x) (f x)) v :=
  fst_ v (fun x => (f x).encode)
#print axioms emitted_terminal_word
#print axioms zero_variable_count
end ETHSharpOuter.PhysicalGreedy.Rounds


