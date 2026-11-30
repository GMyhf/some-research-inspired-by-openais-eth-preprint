import Paper7.PrecisionTransportSignedAddresses
import Paper7.PrecisionTransportSignedBlockFile
import Paper7.NativeValueAddressList

/-! The input's own length bounds every signed numeral and both
references. Charging the equal-stride expansion includes unary
predecessor references in the actual seven-track output media. -/
noncomputable section
namespace Paper7.NativeValueOracle.IntegerFiles.Signed
open NativeBoolean NativeDfsControl NativeDfsControl.Files NativeValueOracle NormalBarrier.QuotientRecovery
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def gates_ (gs:List Gate):=gs.map gateFile
def body (gs:List Gate):Files.Word:=FoldFiles.frames (gates_ gs)
def B_ (gs:List Gate):=(body gs).length
theorem sizes (g:Gate):
    g.digits_.length≤(gateFile g).length ∧ g.x≤(gateFile g).length ∧ g.y≤(gateFile g).length:=by
  simp only [gateFile,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,List.length_cons,List.length_nil]
  omega
theorem member (gs:List Gate) (g:Gate) (h:g∈gs):(gateFile g).length≤B_ gs:=
  Addresses.cell_bound (List.mem_map.mpr ⟨g,h,rfl⟩)
theorem fits (gs:List Gate) (g:Gate) (hg:g∈gs):Fits (B_ gs) g:=by
  cases g with
  | literal neg bits=>exact (sizes (.literal neg bits)).1.trans (member _ _ hg)
  | binary=>trivial
theorem below (g:Gate) (n:ℕ) (left_:g.x<n) (right_:g.y<n):g.Within n:=by
  cases g with
  | literal=>trivial
  | binary=>exact ⟨left_,right_⟩
theorem record_bound {op:Op} (P:ℕ) (ok:op.Within P):(record op).length≤2*P+2:=by
  cases op with
  | constant b=>simp [record]
  | add a b|sub a b|mul a b=>
    change a<P ∧ b<P at ok
    simp only [record,binaryRecord,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
theorem raw_bound (ops:List Op) (P:ℕ) (ok:∀g∈ops,g.Within P):(file ops).length≤ops.length*(2*P+2):=by
  induction ops with
  | nil=>simp [file]
  | cons g gs ih=>
    change (record g++file gs).length≤(gs.length+1)*(2*P+2)
    rw [List.length_append,Nat.succ_mul]
    have one:=record_bound P (ok _ List.mem_cons_self)
    have rest:=ih (fun v h=>ok _ (List.mem_cons_of_mem _ h));omega
theorem valid_bytes (ops:List Op) (base:ℕ) (v:Valid base ops):(Literals.spell ops).length≤
    ops.length*(2*(base+ops.length)+2)*7:=by
  have each (g:Op) (hg:g∈ops):g.Within (base+ops.length):=by
    obtain ⟨i,ite⟩:=List.get_of_mem hg
    have good:=v i
    rw [ite] at good;cases g <;>simp only [Op.Within] at good ⊢ <;>first|trivial|omega
  have raw:=raw_bound ops (base+ops.length) each
  change (Fields.bits (BinaryCode.encode (file ops))).length≤_
  rw [Fields.bits,List.length_ofFn];exact Nat.mul_le_mul_right 7 raw
theorem prefix_bound (gs:List Gate) (j:ℕ):let B:=B_ gs
    (Literals.spell (compile B 0 (gs.take j))).length≤210*(B+1)^4:=by
  intro B;let xs:=gs.take j
  have sub_ (x:Gate) (hx:x∈xs):x∈gs:=List.mem_of_mem_take hx
  have fit (x:Gate) (hx:x∈xs):Fits B x:=fits _ _ (sub_ _ hx)
  have legal:Legal (B+1) xs:=by
    intro i;have x:xs.get i∈gs:=sub_ _ (List.get_mem ..)
    have bound:=member gs _ x
    have left_:=(sizes (xs.get i)).2.1.trans bound;have right_:=(sizes (xs.get i)).2.2.trans bound
    apply below
    · exact Nat.lt_of_le_of_lt left_ (by change B<B+1+i.val;omega)
    · exact Nat.lt_of_le_of_lt right_ (by change B<B+1+i.val;omega)
  have run_:=valid_bytes _ (B+1) (valid B _ xs fit legal)
  rw [compile_length B 0 xs fit] at run_
  have n:xs.length≤B:=by
    have enough (x:List Gate):x.length≤B_ x:=by
      have e:=FoldFiles.length_ (gates_ x);simpa only [gates_,List.length_map] using e
    exact (List.length_take_le' ..).trans (enough gs)
  have ct:stride B*xs.length≤3*(B+1)^2:=by
    change (3*B+3)*_≤_;rw [show 3*B+3=3*(B+1) from by omega,pow_two,←Nat.mul_assoc];gcongr;omega
  have sq:B+1≤(B+1)^2:=by rw [pow_two];exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have leaf:2*(B+1+stride B*xs.length)+2≤10*(B+1)^2:=by
    have u:0<(B+1)^2:=Nat.pow_pos (Nat.succ_pos _);omega
  exact run_.trans ((Nat.mul_le_mul_right 7 (Nat.mul_le_mul ct leaf)).trans_eq (by ring))
end Paper7.NativeValueOracle.IntegerFiles.Signed
#print axioms Paper7.NativeValueOracle.IntegerFiles.Signed.prefix_bound
