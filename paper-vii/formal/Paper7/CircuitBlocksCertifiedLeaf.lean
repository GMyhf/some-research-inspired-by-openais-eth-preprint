import Paper7.CircuitBlocksChart
import Mathlib.Data.List.Sublists

/-! A positive gate-table certificate establishes the actual mixed
leaf promise for every consistency and emitted row. The cut search
may fall back to literal exhaustive evaluation on rejection. -/

namespace Paper7.CircuitBlocks.Certificate
open SharedCircuit TruthCNF QuadraticVerifier SelectedIndex Selected BackdoorCount RankReduction Local
open scoped BigOperators

def verify (B : Block w p n d) (a : Fin p→Bool) (chart : X k→ᵃ[F] X w) (c : Fin n→Bool) :=
  scan (source a c chart) B.table (overrides c (selected (k:=k) c))

theorem verified (B : Block w p n d) (a : Fin p→Bool) (chart : X k→ᵃ[F] X w) (c : Fin n→Bool)
    (r : Tables (k+count c) n) (pass : verify B a chart c=some r) : Local.Quadratic B a chart c := by
  have good (y : X (k+count c)) := scan_exact (source a c chart) B.table c (selected c) r pass y
    (Local.inputs a (chart (Local.values c y).1)) (Local.values c y).2
    (fun i => source_eval a c chart i y) (fun j => selected_eval c j y)
  intro i
  generalize eq : (positions c d).symm i=j
  cases j with
  | inl j =>
    refine ⟨plus (read (selected (k:=k) c j)) (read (r.predicted j.val)),fun y => ?_⟩
    have H := good y j.val
    have small : check (selected (k:=k) c j)=true := by simp [check,selected]
    rw [Local.equation,eq,Local.residual,plus_eval,read_eval _ small,read_eval _ H.2.2.1,
      selected_eval,H.1]
  | inr s =>
    refine ⟨plus (read (r.output (B.emit s))) (constant (GateRows.bit (want B a s))),fun y => ?_⟩
    have H := good y (B.emit s)
    rw [Local.equation,eq,Local.residual,plus_eval,read_eval _ H.2.2.2,H.2.1,const_eval]

def candidates (n t : ℕ) := (List.range (t+1)).flatMap (fun j => (List.finRange n).sublistsLen j)

theorem candidate_count (n t : ℕ) : (candidates n t).length=∑j∈Finset.range (t+1),n.choose j := by
  simp only [candidates,List.length_flatMap,List.length_sublistsLen,List.length_finRange]
  have re : (List.range (t+1)).toFinset=Finset.range (t+1) := by ext j; simp
  rw [←re]
  exact (List.sum_toFinset (fun a => n.choose a) List.nodup_range).symm

def evaluatePin (B : Block w p n d) (a : Fin p→Bool) (x : X w) : Bool :=
  decide (∀i,B.table.run (Gate.value (Local.inputs a x)) (B.emit i)=want B a i)

def exhaustive (B : Block w p n d) (a : Fin p→Bool) (chart : X k→ᵃ[F] X w) :=
  (Finset.univ.filter (fun y : X k => evaluatePin B a (chart y)=true)).card

theorem exhaustive_exact (B : Block w p n d) (a : Fin p→Bool) (chart : X k→ᵃ[F] X w) :
    exhaustive B a chart=mass (fun y => Accept B a (chart y)) := by
  classical
  rw [exhaustive,mass,Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1
  ext y
  simp [evaluatePin,Accept]

def attempt (B : Block w p n d) (a : Fin p→Bool) (chart : X k→ᵃ[F] X w) : List (List (Fin n))→ℤ
  | [] => (exhaustive B a chart:ℤ)
  | ids::tail =>
    let c := fun i => decide (i∈ids)
    match verify B a chart c with
    | none => attempt B a chart tail
    | some _ => (leaf B a chart c).streamValue

theorem attempt_exact (B : Block w p n d) (a : Fin p→Bool) (chart : X k→ᵃ[F] X w) (t : ℕ) :
    attempt B a chart (candidates n t)=(mass (fun y => Accept B a (chart y)):ℤ) := by
  generalize candidates n t=ls
  induction ls with
  | nil => exact congrArg (fun m:ℕ => (m:ℤ)) (exhaustive_exact B a chart)
  | cons ids rest ih =>
    rw [attempt]
    split
    · exact ih
    · next r h => exact (leaf_exact B a chart _ (verified B a chart _ r h)).1

end Paper7.CircuitBlocks.Certificate
#print axioms Paper7.CircuitBlocks.Certificate.verified
#print axioms Paper7.CircuitBlocks.Certificate.attempt_exact
