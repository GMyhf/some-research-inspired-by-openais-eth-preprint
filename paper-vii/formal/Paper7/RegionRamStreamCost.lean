import Paper7.RegionRamWire
/-! Each address in the head's output is consumed once. Both the
self-delimiting digits and the individual bit-addressed RAM operations
are charged, for reads as well as writes. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Ram
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

def instructions (wire:Word):List Word:=decode wire.length wire
def transfers (wire:Word):ℕ:=3*wire.length+((instructions wire).map Tables.price).sum+1
def setAll (m:Tables.Memory):List Word→Word→Tables.Memory
  | key::ks,b::bs=>setAll (Tables.put m key b) ks bs
  | _,_=>m
def writeWire (m:Tables.Memory) (wire value:Word):Tables.Memory:=setAll m (instructions wire) value

theorem transfer_cost (xs:List Word):transfers (stream xs)=4*(stream xs).length+1:=by
  have spelling:(stream xs).length=(xs.map Tables.price).sum:=by
    induction xs with
    | nil=>rfl
    | cons x xs ih=>rw [stream_cons,Product.pair_size,List.map_cons,List.sum_cons,Tables.price,ih];omega
  rw [transfers,instructions,decoded _ _ (stream_length _),←spelling];omega

theorem write_at (m:Tables.Memory) (key:ℕ→Word) (j:ℕ) (bs:Word):
    setAll m ((List.range' j bs.length).map key) bs=(Tables.writeFrom m key j bs).1:=by
  induction bs generalizing j m with
  | nil=>rfl
  | cons b bs ih=>
    simp only [List.length_cons,List.range'_succ,List.map_cons,setAll,Tables.writeFrom]
    exact ih _ _

theorem write_wire (m:Tables.Memory) (q:Demand.Query) (value:Word) (fit:value.length=width q.x ⟨q.v,q.live⟩):
    writeWire m (stream (keys q)) value=(store m q.x.limit q.v q.pins value).1:=by
  rw [writeWire,instructions,decoded _ _ (stream_length _),keys,←fit,List.range_eq_range']
  exact write_at m _ 0 value

def cells (x:Source):ℕ:=8*(bound x.limit+1)^2*max 1 x.total

theorem region_cells (q:Demand.Query) (k:Word) (mem:k∈keys q):2^k.length≤cells q.x:=by
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp mem
  have summand:2^(q.x.region q.v).ports≤q.x.total:=by
    change q.x.entries q.v≤q.x.offset q.x.rows.length
    exact (Nat.le_add_left (q.x.entries q.v) (q.x.offset q.v)).trans
      (q.x.strict_offset.monotone q.live)
  exact (byte_cells q j).trans (Nat.mul_le_mul_left _ (summand.trans (le_max_right ..)))

theorem scan_bound (x:Source):cells x=8*(bound x.limit+1)^2*max 1 (∑v∈Finset.range x.rows.length,2^(x.region v).ports):=by
  rw [cells,Source.total,Source.offset_sum];rfl

end Paper7.RegionHierarchy.Deployment.Ram
#print axioms Paper7.RegionHierarchy.Deployment.Ram.write_wire
#print axioms Paper7.RegionHierarchy.Deployment.Ram.region_cells
