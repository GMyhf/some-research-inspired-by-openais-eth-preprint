import CanonicalRowProjection
import NativeProducerAssembly

/-! Occurrence counters query the actual serial CNF on their caller tape. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7.NativeDfsControl.Files
open SharpUpper.Canonical (cpInput Rows row)
local notation "cPair" => Paper7.NativeDfsControl.Files.pair
local notation "cTally" => Paper7.NativeDfsControl.Files.tally

theorem unary_equal {I : Type} (x y : I → Nat) :
    Prints (fun i=>cPair (cTally (x i)) (cTally (y i)))
      (fun i=>if x i=y i then [true] else []) := by
  let src : I → Word := fun i=>cPair (cTally (x i)) (cTally (y i))
  let p := copy src
  let lr := difference (fun i=>cTally (x i)) (fun i=>cTally (y i))
  let rl := difference (fun i=>cTally (y i)) (fun i=>cTally (x i))
  let both := lr.append ((p.second.both p.first).then_ rl)
  apply (both.ifEmpty (constant src [true]) (constant src [])).congr
  intro i
  change (if (cTally ((cTally (x i)).length-(cTally (y i)).length) ++
    cTally ((cTally (y i)).length-(cTally (x i)).length)).length = 0
    then [true] else []) = _
  have h : (x i - y i=0 ∧ y i - x i=0) ↔ x i=y i := by omega
  simp [tally,h]

theorem literal_match :
    Computes (fun a : LiteralAddress × Nat=>cPair a.1.source (cTally a.2))
      (fun a=>if ((a.1.p.rows.get a.1.p.c).get a.1.j)/2=a.2 then [true] else []) := by
  let src : LiteralAddress × Nat → Word := fun a=>cPair a.1.source (cTally a.2)
  let x : LiteralAddress × Nat → Nat := fun a=>((a.1.p.rows.get a.1.p.c).get a.1.j)/2
  let p := copy src
  let actual := p.first.computes.then_ (read_literal_variable.reindex Prod.fst)
  exact (actual.both p.second.computes).then_ (unary_equal x Prod.snd).computes

structure ProbeClause where
  p : ClauseAddress
  variableId : Nat
  nonempty : 0 < (p.rows.get p.c).length

def ProbeClause.context (a : ProbeClause) := cPair a.p.source (cTally a.variableId)
def ProbeClause.count (a : ProbeClause) := (a.p.rows.get a.p.c).length
def ProbeClause.rowHit (a : ProbeClause) (j : Nat) : Word :=
  if h : j<a.count then
    if ((a.p.rows.get a.p.c).get ⟨j,h⟩)/2=a.variableId then [true] else []
  else []

/-- The source contains one raw ragged CNF context and a variable probe. The
actual scanner loops through literal ordinals; repeated signs of a variable
may emit multiple ticks. This is not yet the cross-clause slot canonicalizer. -/
theorem within_clause_probe :
    Computes (fun a : ProbeClause=>cPair a.context (cTally a.count))
      (fun a=>Paper7.NativeDfsBatch.collected a.rowHit a.count) := by
  apply collect_rows ProbeClause.context ProbeClause.count ProbeClause.rowHit (fun a=>a.nonempty)
  let I := Σ a : ProbeClause, Fin a.count
  let src : I → Word := fun a=>cPair a.1.context (cTally a.2.val)
  let p := copy src
  have prep := (p.first.first.both p.second).both p.first.second
  let addr : I → LiteralAddress × Nat := fun a=> (⟨a.1.p,a.2⟩,a.1.variableId)
  exact (prep.computes.then_ (literal_match.reindex addr)).congr
    (by rintro ⟨a,⟨j,h⟩⟩; simp only [Function.comp_apply,addr,ProbeClause.rowHit,dif_pos h])

theorem prepare_count_probe :
    Computes ProbeClause.context (fun a=>Paper7.NativeDfsBatch.collected a.rowHit a.count) := by
  let p := copy ProbeClause.context
  have actual := p.first.computes.then_ (read_clause_row.reindex ProbeClause.p)
  have counts : Computes ProbeClause.context (fun a=>cPair (cTally a.count)
    (SharpUpper.Canonical.serial ((a.p.rows.get a.p.c).map SharpUpper.Canonical.signed))) :=
    actual.congr (fun _=>rfl)
  exact (p.computes.both counts.first).then_ within_clause_probe

#print axioms unary_equal
#print axioms literal_match
#print axioms within_clause_probe
#print axioms prepare_count_probe
end
end SharpETH.Fixed.Producer


