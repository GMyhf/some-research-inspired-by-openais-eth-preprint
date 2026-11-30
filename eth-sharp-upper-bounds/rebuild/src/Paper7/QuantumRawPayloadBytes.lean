import Paper7.NativeDfsRawParameterFields
import Paper7.NativeDfsRawFiles
import Paper7.NativeDfsFileSplit
import Paper7.NativeMomentSource

/-! Extracting an unbounded payload does not require expressing its size
in terms of the shape parameters. All words in the raw alphabet have
eight tracks and the final terminator is present even for empty data. -/
noncomputable section
namespace Paper7.QuantumRawPayload
open NativeBinary NativeGraphFrame NativeDfsControl.Files
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages ReductionLanguages
def bits (hk:k≤252) (b:Bool):Fin 8→Bool:=(RawFamily.alphabet hk).put (some (.payload b))
def word (hk:k≤252) (b:Bool):=List.ofFn (bits hk b)
def first (hk:k≤252) (xs:List Bool):=xs.flatMap (word hk)
def tail_ (hk:k≤252) (xs:List Bool):=first hk xs++bytes hk .end_
def block (hk:k≤252) (xs:List Bool) (j:ℕ):=word hk (xs[j]?.getD false)
theorem counted (hk:k≤252) (xs:List Bool):NativeMoment.blocks xs.length (block hk xs)=first hk xs:=by
  have exact_:(List.range xs.length).map (fun i=>xs[i]?.getD false)=xs:=by
    apply List.ext_getElem
    · simp
    · intro i hi hj;simp [hj]
  rw [first,←exact_];conv_lhs=>rw [exact_]
  rw [List.flatMap_map];rfl
theorem size (hk:k≤252) (xs:List Bool):(tail_ hk xs).length=8*(xs.length+1):=by
  have hb:=NativeMoment.blocks_length 8 xs.length (block hk xs) (fun _=>List.length_ofFn)
  rw [tail_,List.length_append,←counted,hb,bytes,List.length_ofFn];omega
theorem distinct (hk:k≤252):∃j:Fin 8,bits hk false j≠bits hk true j:=by
  by_contra! all_
  have eq:=congrArg (RawFamily.alphabet hk).get (funext all_)
  change (RawFamily.alphabet hk).get ((RawFamily.alphabet hk).put (some (.payload false)))=
    (RawFamily.alphabet hk).get ((RawFamily.alphabet hk).put (some (.payload true))) at eq
  rw [(RawFamily.alphabet hk).exact,(RawFamily.alphabet hk).exact] at eq;cases eq
def pin (hk:k≤252):Fin 8:=Classical.choose (distinct hk)
def key (hk:k≤252):=bits hk true (pin hk)
theorem decoded (hk:k≤252) (b:Bool):decide (bits hk b (pin hk)=key hk)=b:=by
  cases b
  · exact decide_eq_false (Classical.choose_spec (distinct hk))
  · exact decide_eq_true rfl
theorem stored (hk:k≤252) (xs:List Bool) (i:Fin xs.length) (j:Fin 8):
    memory (tail_ hk xs) (8*i.val+j.val:ℕ)=bits hk (xs.get i) j:=by
  let m:=memory (tail_ hk xs)
  have part:= (view_split m 0 (first hk xs) (bytes hk .end_) (memory_view _)).1
  rw [←counted hk xs] at part
  have cell:=NativeMoment.blocks_field 8 xs.length 0 i.val (block hk xs) (fun _=>List.length_ofFn) m i.isLt part
  rw [Nat.zero_add] at cell
  have read:=view_field m (8*i.val) 8 _ cell j
  simpa only [block,word,List.getElem?_eq_getElem i.isLt,Option.getD_some] using read
theorem bare (hk:k≤252) (v:Fin k→ℕ) (xs:List Bool):rawSource hk v xs=(RawFamily.header v k le_rfl).flatMap (bytes hk)++tail_ hk xs:=by
  simp only [rawSource,RawFamily.binarySource,exact_bytes,RawFamily.file,List.flatMap_append,List.flatMap_map,List.flatMap_singleton,tail_,first,bytes,List.append_assoc]
  rfl
theorem after_ {α:Type u} (hk:k≤252) (v:α→Fin k→ℕ) (xs:α→List Bool):
    Prints (fun a=>rawSource hk (v a) (xs a)) (fun a=>tail_ hk (xs a)):=by
  let src:=fun a=>rawSource hk (v a) (xs a)
  let hd:=fun a=>(RawFamily.header (v a) k le_rfl).flatMap (bytes hk)
  have hdr:=emits_header src hk v (raw_field v xs hk) k le_rfl
  let expanded:=(copy src).congr (fun a=>bare hk (v a) (xs a))
  have split:=splitAt_ hd (fun a=>tail_ hk (xs a)) (fun a=>tally (hd a).length) (fun _=>List.length_replicate)
  exact ((hdr.length_.both expanded).then_ split).second
#print axioms after_
end Paper7.QuantumRawPayload
end
