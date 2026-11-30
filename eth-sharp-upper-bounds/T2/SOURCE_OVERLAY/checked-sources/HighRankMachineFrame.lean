import HighBranchRankValues
import HighBranchRowsStep
import HighBranchCall

namespace SharpETH.HighLaunch
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.ReductionLanguages
open SharpETH.Compact
open NativeHighTerm (mask)
open SharpUpper.Canonical (encodeList pair_length)
set_option autoImplicit false
set_option warningAsError true

def Query.static (q : Query) := pair (List.ofFn (flags q)) (encodeList q.encRow q.rows)
noncomputable def Query.state (q : Query) (i : ℕ) :=
  pair q.static (pair (packRank q i) (lowBits (q.n+1) (rankCount q i)))

abbrev Position := Σ q : Query, Fin (2^Width q)
noncomputable def branchFor (p : Position) : BranchCall :=
  ⟨p.1,branchAt p.1 p.2,rankCount p.1 p.2.val⟩

noncomputable def stateIn (p : Position) := false::p.1.state p.2.val
noncomputable def stateOut (p : Position) :=
  decide (p.2.val+1=2^Width p.1)::p.1.state (p.2.val+1)

theorem print_branch_input :
    Prints stateIn (fun p=>pair ((branchFor p).q.raw (branchFor p).h) (branchFor p).word) := by
  let p := dropOne (fun _ : Position=>false) (fun p=>p.1.state p.2.val)
  have comp : Prints stateIn (fun p : Position=>masksSource p.1 (branchAt p.1 p.2)) := by
    apply (p.first.first.both p.second.first).congr
    intro a
    simp only [masksSource,compressed_at]
  have sides := comp.then_ (prints_masks.reindex (fun p : Position=>⟨p.1,branchAt p.1 p.2⟩))
  exact (sides.first.both (sides.second.both p.first.second)).both p.second.second

theorem branch_reply_exact (p : Position) :
    (branchFor p).output = lowBits (p.1.n+1) (rankCount p.1 (p.2.val+1)) := by
  change lowBits (p.1.n+1) ((rankCount p.1 p.2.val + p.1.liveCount (branchAt p.1 p.2)) %
    2^(p.1.n+1)) = lowBits (p.1.n+1) (rankCount p.1 (p.2.val+1))
  rw [←rankCount_next]
  rw [Nat.mod_eq_of_lt]
  exact (rankCount_bound p.1 _).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem advance_after_reply :
    Prints (fun p : Position=>pair (branchFor p).output (stateIn p)) stateOut := by
  let saved := copy (fun p : Position=>pair (branchFor p).output (stateIn p))
  let p := saved.second.then_ (dropOne (fun _ : Position=>false) (fun p=>p.1.state p.2.val))
  let bump := p.second.first.then_ advance_rank
  have flag := bump.then_ (Paper7.NativeDfsLeaf.MaskFile.takeBit
       (fun p : Position=>decide (p.2.val+1=2^Width p.1)) (fun p=>packRank p.1 (p.2.val+1)))
  have counter := bump.then_ (dropOne
       (fun p : Position=>decide (p.2.val+1=2^Width p.1)) (fun p=>packRank p.1 (p.2.val+1)))
  have w := saved.first.congr branch_reply_exact
  exact flag.append (p.first.both (counter.both w))

theorem state_length (q : Query) (i : ℕ) :
    (q.state i).length=2*q.static.length+2*Width q+q.n+3 := by
  simp [Query.state,exact_pair_length,packRank,Paper7.NativeDfsLeaf.MaskFile.size,lowBits_length]
  omega

#print axioms print_branch_input
#print axioms branch_reply_exact
#print axioms advance_after_reply
#print axioms state_length
end SharpETH.HighLaunch
