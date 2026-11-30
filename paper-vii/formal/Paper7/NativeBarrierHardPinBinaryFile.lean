import Paper7.NativeBarrierHardPinCost
import Paper7.FinitePrecisionStreamLists
namespace Paper7.NativeHardPins.Physical
open BitStream CircuitEncoding
def names : Sparse.IndexWord ≃ ℕ×Bool×ℕ×Bool where
  toFun x:=(x.wire,x.interior,x.ordinal,x.side)
  invFun x:=⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
  left_inv _:=rfl
  right_inv _:=rfl
def nameCodec:Codec Sparse.IndexWord:=(header.pair (Codec.flag.pair (header.pair Codec.flag))).via names
def tableData : Tables.Stored Sparse.IndexWord ≃ List Sparse.IndexWord × List (List Bool×Bool) where
  toFun r:=(r.ports,r.cells)
  invFun r:=⟨r.1,r.2⟩
  left_inv _:=rfl
  right_inv _:=rfl
def cellCodec:=((sequence Codec.flag).pair Codec.flag)
def tableCodec:Codec (Tables.Stored Sparse.IndexWord):=((sequence nameCodec).pair (sequence cellCodec)).via tableData
def binary (c:Circuit (Fin w)) (ps:Pins w):List Bool:=(sequence tableCodec).bits (compiled c ps).1

theorem read_binary (c:Circuit (Fin w)) (ps:Pins w):
    (sequence tableCodec).parse (binary c ps)=some ((compiled c ps).1,[]):=(sequence tableCodec).parse_bits _

theorem address_price (v:Sparse.IndexWord) (W:ℕ) (a:v.wire<2^W) (b:v.ordinal<2^W):nameCodec.size v≤4*W+4:=by
  have x:= (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr (Nat.succ_le_of_lt a)
  have y:= (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr (Nat.succ_le_of_lt b)
  change Nat.clog 2 (v.wire+1)≤W at x;change Nat.clog 2 (v.ordinal+1)≤W at y
  change 2*(Nat.clog 2 (v.wire+1))+1+(1+(2*(Nat.clog 2 (v.ordinal+1))+1+1))≤_;omega

theorem table_price (c:Circuit (Fin w)) (ps:Pins w) (row:Tables.Record Sparse.IndexWord) (present:row∈rows (formula c ps)):
    tableCodec.size (Tables.emit row)≤12*wordWidth (records c)+93:=by
  let S:=records c;let W:=wordWidth S
  have short:=((bounded c ps).2 row present)
  have addrs:∀v∈row.ports,nameCodec.size v≤4*W+4:=by
    obtain ⟨original,_,rfl⟩:=List.mem_map.mp present
    intro addr mem;obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem
    have h:=Sparse.named_bounds c ps i
    have positive:1≤S:=by unfold S records;omega
    have large:12*S≤65536*(S+2)^2:=by nlinarith [Nat.zero_le (S*S)]
    have a:(Sparse.name _ i).wire<S:=h.1
    exact address_price _ W (storage S _ (by omega)) (storage S _ (h.2.le.trans large))
  have addr:=list_uniform nameCodec row.ports (4*W+4) addrs
  have hcells:∀v∈row.rows,cellCodec.size v≤8:=by
    rintro v mem;obtain ⟨bits,h,rfl⟩:=List.mem_map.mp mem
    have hlen:bits.length≤3:=(Tables.word_length _ _ h).le.trans short
    have bit:=list_uniform Codec.flag bits 1 (fun _ _=>le_rfl)
    change listSize Codec.flag bits+1≤8;omega
  have cc:=list_uniform cellCodec row.rows 8 hcells
  have hr:row.rows.length≤8:=by rw [Tables.Record.rows,List.length_map,Tables.rows_count];exact Nat.pow_le_pow_right (by decide) short
  have aa: (4*W+4+1)*row.ports.length≤(4*W+4+1)*3:=Nat.mul_le_mul_left _ short
  change listSize nameCodec row.ports+listSize cellCodec row.rows≤12*W+93;omega

theorem binary_size (c:Circuit (Fin w)) (ps:Pins w):
    (binary c ps).length≤1+(12*wordWidth (records c)+94)*(40*records c):=by
  let F:=formula c ps
  rw [binary,Codec.bit_length]
  change listSize tableCodec (compiled c ps).1≤_
  simp only [compiled,prepare,RAM.parsed,Tables.writeFile]
  apply (list_uniform _ _ (12*wordWidth (records c)+93) ?_).trans
  · simp only [List.length_map];exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (bounded c ps).1) _
  · intro r present;obtain ⟨old_,mem,rfl⟩:=List.mem_map.mp present;exact table_price c ps old_ mem

end Paper7.NativeHardPins.Physical
#print axioms Paper7.NativeHardPins.Physical.read_binary
#print axioms Paper7.NativeHardPins.Physical.binary_size

