import Paper7.DNNFOriginalPublicJointAddresses
import Paper7.DNNFOriginalPublicBankMux

/-! Actual child/parent markers and original stored records are both
strictly before the next write. These facts justify the data-dependent
sparse lookup, including the all-zero representation for an absent bag. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter
open SourceTape SourceTape.BagSource SourceTape.BagSource.ClauseScan SourceTape.BagSource.LocalTables SourceTape.BagScan Origins

set_option maxRecDepth 8192

structure Proper (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) : Prop where
  connected : s.asTree.connected
  primal : s.asTree.primal F
  width : ∀i,(s.asTree.atBag i).card≤w

theorem terminal_room (g : Geometry d) (geo:Exact g v s F w) (z : ℕ) (hz:z<workAddr s F w):g.localAt.eval v+z<g.pre.eval v:=
  localReader.contained (middle g.size g.start) (localCost g.size g.masks) v LocalScanner.memoryTape 0 z
    (hz.le.trans (work_bound g.size g.masks v s F w geo.size geo.masks))

theorem original_room (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (k : Fin (paths s).length) (u : Fin w)
    (j : Fin (addressWidth m+1)) : StableFilter.cell (bankPos s F w k.val) (addressWidth m) u.val j.val<workAddr s F w:=by
  have bounded:=inside_bank s (inputLength s F) (addressWidth m) w k u
  change location (bankPos s F w k.val) (addressWidth m) u.val+1+addressWidth m≤basis s F w at bounded
  have hj:=j.isLt
  unfold StableFilter.cell workAddr tableStart
  omega

theorem truth_room (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (k : Fin (paths s).length) (r : Fin (2^w)):
    outAddr s F w k.val r.val<workAddr s F w:=by
  have big:=Nat.mul_le_mul_right (2^w) k.isLt
  rw [Nat.succ_mul] at big
  have small:=r.isLt;unfold outAddr workAddr;omega

theorem stored_name {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (data : Complete g v s F w old out)
    (geo : Exact g v s F w) (good : Proper s F w) (k : Fin (paths s).length) (u : Fin w) (j : Fin (addressWidth m+1)) :
    let a:=StableFilter.cell (bankPos s F w k.val) (addressWidth m) u.val j.val
    g.localAt.eval v+a<g.output.eval v ∧ out (g.localAt.eval v+a:ℕ)=StableFilter.packed (nameList (originalBag s k.val)) u.val j.val:=by
  let a:=StableFilter.cell (bankPos s F w k.val) (addressWidth m) u.val j.val
  have reach:=original_room s F w k u j
  have limit_:a≤(localCost g.size g.masks).eval v:=reach.le.trans (work_bound g.size g.masks v s F w geo.size geo.masks)
  exact ⟨(terminal_room g geo a reach).trans_le (g.origin_before v),(data.localCell a limit_).trans
    (slot_raw s F w good.connected good.primal good.width k u.val u.isLt j.val j.isLt)⟩

theorem stored_truth {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (data : Complete g v s F w old out)
    (geo : Exact g v s F w) (good : Proper s F w) (k : Fin (paths s).length) (r : Fin (2^w)) :
    let a:=outAddr s F w k.val r.val
    g.localAt.eval v+a<g.output.eval v ∧ out (g.localAt.eval v+a:ℕ)=F.all (requirement s k (valuation (nameList (originalBag s k.val)) w r.val)):=by
  let a:=outAddr s F w k.val r.val
  have reach:=truth_room s F w k r
  have limit_:a≤(localCost g.size g.masks).eval v:=reach.le.trans (work_bound g.size g.masks v s F w geo.size geo.masks)
  exact ⟨(terminal_room g geo a reach).trans_le (g.origin_before v),(data.localCell a limit_).trans
    (allowed_raw s F w good.connected good.primal good.width k r)⟩

theorem stored_marker (g : Geometry d) (data : Complete g v s F w old out) (geo : Exact g v s F w) (i : Term d)
    (hi:i.eval v<Operand.rowCount (postorder s).length w) (side : Side) (k : Fin (paths s).length) :
    let mark:=(g.desc i side.pin (.constant 0)).eval v+k.val
    mark<g.output.eval v ∧ out mark=decide (side.ordinal ((generate w (postorder s))[i.eval v]?)=some k.val):=by
  have before:k.val<Operand.rowWidth (postorder s).length w:=by
    have fit:=k.isLt.trans_le (bag_events s)
    unfold Operand.rowWidth;omega
  have same:(g.desc i side.pin (.constant 0)).eval v+k.val=Operand.address (g.pre.eval v) (postorder s).length w (i.eval v) (Operand.slot side.pin).val k.val:=by
    rw [g.desc_value geo]
    simp only [Term.eval,Operand.address,Cuboid.index,Nat.add_zero]
  dsimp only
  rw [same]
  refine ⟨g.desc_room geo _ _ _ hi (Operand.slot side.pin).isLt before,?_⟩
  have observed:=data.descriptor (i.eval v) hi (Operand.slot side.pin).val (Operand.slot side.pin).isLt k.val before
  rw [Operand.channel_slot] at observed;exact observed.trans (side_digit ..)

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.stored_name
