import ClauseRealTerminalABI
import ClauseRealScoreABI
import ClauseRankQuery

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask)
open SharpETH.Compact.NativeIncidenceEnvelope (Query rowFrames)
open SharpUpper.Canonical (serial)

abbrev BooleanRow {k : Nat} (s : BankContext k) := Fin s.clauses.length → Bool

/-- Implementation choice: emit the canonical doubled clause address and
the homogeneous row's incidence bit, exactly once per original column. The
only zero-bit digits are inert and the actual receiver output is sparse. -/
def BankContext.basisDigit {k} (s : BankContext k)
    (cap : 2*s.clauses.length≤2^(s.w+1)) (row : BooleanRow s)
    (i : Fin s.clauses.length) : s.Digit :=
  ⟨2*i.val+(row i).toNat,by
    have h : (row i).toNat<2 := by cases row i <;> decide
    have hi := i.isLt
    exact ⟨(show 2*i.val+(row i).toNat<2*s.clauses.length by omega).trans_le cap,by omega⟩⟩

def BankContext.basisFrame {k} (s : BankContext k) (cap : 2*s.clauses.length≤2^(s.w+1))
    (r : BooleanRow s) : List s.Digit :=
  List.ofFn (s.basisDigit cap r)

def BankContext.basisFrames {k} (s : BankContext k) (cap : 2*s.clauses.length≤2^(s.w+1))
    (rows : List (BooleanRow s)) : List (List s.Digit) :=
  rows.map (s.basisFrame cap)

def queryJoin (n : Nat) (rs ts : List (List (Finset (Fin n)))) : Query := ⟨n,rs++ts⟩

theorem rowFrames_append {n : Nat} (rs ts : List (List (Finset (Fin n)))) :
    rowFrames (rs++ts) = rowFrames rs ++ rowFrames ts := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    change SharpUpper.Canonical.pair (SharpETH.Compact.NativeSupportNormalize.records a) [] ++
      rowFrames (rs++ts) = (SharpUpper.Canonical.pair
        (SharpETH.Compact.NativeSupportNormalize.records a) [] ++ rowFrames rs) ++ rowFrames ts
    rw [ih,List.append_assoc]

/-- Real serializer consumer. Each premise speaks about bits computed from
one original source, not supplied per-input precomputation for the merged bank. -/
theorem join_actual_queries {α : Type} (src : α→Word) (n : α→Nat)
    (rs ts : (x : α)→List (List (Finset (Fin (n x)))))
    (left : Computes src (fun x=>(Query.mk (n x) (rs x)).input))
    (right : Computes src (fun x=>(Query.mk (n x) (ts x)).input)) :
    Computes src (fun x=>(queryJoin (n x) (rs x) (ts x)).input) := by
  have p := copy (fun x=>pair (tally (n x)) (rowFrames (rs x)))
  have q := copy (fun x=>pair (tally (n x)) (rowFrames (ts x)))
  have a := left.then_ p.first.computes
  have b := (left.then_ p.second.computes).append (right.then_ q.second.computes)
  apply (a.both b).congr
  intro x
  change pair (tally (n x)) (rowFrames (rs x) ++ rowFrames (ts x)) =
    pair (tally (n x)) (rowFrames (rs x++ts x))
  rw [rowFrames_append]

theorem request_basis_bank {α : Type} {k : Nat} (src : α→Word) (s : α→BankContext k)
    (rows : (x : α)→List (List (s x).Digit))
    (w : Prints src (fun x=>tally ((s x).w+1)))
    (cnf : Prints src (fun x=>SharpUpper.Canonical.source (s x).n
      ((s x).clauses.map (List.map Subtype.val))))
    (bits : Prints src (fun x=>serialInput (s x).rankWord (rows x))) :
    Computes src (fun x=>((s x).plainQuery (rows x)).input) :=
  (w.both (cnf.both bits)).computes.then_
    ((proper_raw_canonical_history_query k).reindex (fun x : α=>⟨s x, rows x⟩))

#print axioms queryJoin
#print axioms rowFrames_append
#print axioms join_actual_queries
#print axioms request_basis_bank
end SharpETH.GeneralSender.ClauseBank
