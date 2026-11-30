import SharpFlowerBankGenericLaw
import ClauseTannerGreedyMetadata

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open Paper7 Paper7.MainSparse Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask)
open CanonicalStreamExact CanonicalSource
open SharpETH.GeneralSender.ClauseBank
open SharpUpper.Canonical (source parse parse_source)

def actualTannerLeaf {k : Nat} (x : Legal (k:=k))
    (h : LeafBypass.Continue (normalized x.leafDecode)) : TannerLeaf :=
  let p := sender_domain (normalized x.leafDecode) h
  ⟨(x.vars,codesRows (normalized x.leafDecode)), p.1, p.2.1⟩

def actualTannerBank {k : Nat} (x : Legal (k:=k))
    (h : LeafBypass.Continue (normalized x.leafDecode)) : BankContext k :=
  bank x ((actualTannerLeaf x h).addrWidth k) h

theorem actual_tanner_leaf_wire {k : Nat} (x : Legal (k:=k))
    (h : LeafBypass.Continue (normalized x.leafDecode)) :
    leafWire (actualTannerLeaf x h) = tannerSource (normalized x.leafDecode) := rfl

theorem actual_tanner_bank_rows {k : Nat} (x : Legal (k:=k))
    (h : LeafBypass.Continue (normalized x.leafDecode)) :
    (actualTannerBank x h).clauses.map (List.map Subtype.val) = (actualTannerLeaf x h).val.2 := by
  have q := congrArg parse (bank_source x ((actualTannerLeaf x h).addrWidth k) h)
  rw [parse_source,parse_source] at q
  exact congrArg Prod.snd (Option.some.inj q)

theorem actual_tanner_bank_width {k : Nat} (x : Legal (k:=k))
    (h : LeafBypass.Continue (normalized x.leafDecode)) :
    (actualTannerBank x h).w = (actualTannerLeaf x h).addrWidth k ∧
    (actualTannerBank x h).clauses.length ≤ 2^(actualTannerBank x h).w := by
  refine ⟨rfl,?_⟩
  have hc := congrArg List.length (actual_tanner_bank_rows x h)
  rw [List.length_map] at hc
  change _ ≤ 2^((actualTannerLeaf x h).addrWidth k)
  rw [hc]
  exact greedy_addr_fits k (actualTannerLeaf x h)

theorem actual_tanner_leaf_cap {k : Nat} (x : Legal (k:=k))
    (h : LeafBypass.Continue (normalized x.leafDecode))
    (m : x.M = ETHSharpOuter.sourceParameter k x.vars)
    (m2 : 2 ≤ x.M) (hk : 0 < k)
    (stop : ∀ c H, ¬ violation x.form x.M c H) (v : Fin x.vars) :
    let s := actualTannerLeaf x h
    (s.val.2.filter (fun row =>
      decide ((Polarity.sourceName x.vars (v,false)).val ∈ row))).length +
    (s.val.2.filter (fun row =>
      decide ((Polarity.sourceName x.vars (v,true)).val ∈ row))).length ≤ s.B k := by
  dsimp only
  change _ ≤ certifiedB k x.vars
  have bound : x.M ≤ 2^(ETHSharpOuter.ThinSparse.safetyExponent k+2) *
      (Nat.clog 2 x.vars+1)^2 := by
    rw [m]
    exact ETHSharpOuter.source_parameter_bound k x.vars
  exact (terminal_source_occurrence x m2 hk stop v).trans
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left bound _))

theorem actual_tanner_output {k : Nat} (x : Legal (k:=k))
    (h : LeafBypass.Continue (normalized x.leafDecode)) :
    mask (x.vars+1) (actualTannerBank x h).satCount = answer (normalized x.leafDecode) := by
  have q := bank_count x ((actualTannerLeaf x h).addrWidth k) h
  change (actualTannerBank x h).satCount=weight x.form (fun _=>(1:ℕ)) at q
  rw [q]
  change _=mask (x.vars+1) (weight (relabelRows (normalized x.leafDecode).rows) (fun _=>(1:ℕ)))
  rw [show relabelRows (normalized x.leafDecode).rows=x.form from x.leafDecode_form]
  rfl

/-- Attach a fixed solver using the original n,m-dependent Tanner metadata.
On trivial branches no solver input or charge is assumed. An actual ordinary
FileCall on the live source is still required; this theorem does not supply it. -/
theorem senderLeafLaw_of_actual_tanner {k : Nat} (D : Decider) (d : Fin D.k)
    (DT DW : Nat→Nat)
    (calls : ∀ (x : Legal (k:=k)),
      x.M=ETHSharpOuter.sourceParameter k x.vars →
      (∀ c H, ¬violation x.form x.M c H) → clean x.form →
      ∀ pos : LeafBypass.Continue (normalized x.leafDecode),
      ∃ t≤DT x.vars, FileCall.Returns D d
        (Fields.word (leafWire (actualTannerLeaf x pos)))
        (Fields.word (mask (x.vars+1) (actualTannerBank x pos).satCount)) t (DW x.vars)) :
    senderLeafLaw k D d DT DW := by
  classical
  intro x m stop clean_
  dsimp only
  intro good
  have pos : LeafBypass.Continue (normalized x.leafDecode) := by
    unfold liveTag at good
    exact of_decide_eq_true good
  obtain ⟨t,ht,ret⟩ := calls x m stop clean_ pos
  rw [actual_tanner_leaf_wire,actual_tanner_output] at ret
  exact ⟨t,ht,ret⟩

#print axioms actual_tanner_leaf_wire
#print axioms actual_tanner_bank_rows
#print axioms actual_tanner_bank_width
#print axioms actual_tanner_leaf_cap
#print axioms actual_tanner_output
#print axioms senderLeafLaw_of_actual_tanner
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer
