import Paper7.NativeGraphRawFrame
import Paper7.CircuitBlocksBoundaryPlainPlan
import Paper7.CircuitLanguageExactWidthCNFSegment

namespace Paper7.QuadraticVerifier.BackdoorCount.PairAppend
open NativeBinary CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
open CountCompiler.GateCNF Counter WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation PermissionBarePhysicalField NativePhysicalSlots.Stream

def header (j:Term k):Rel k:=.and (.not (.read j)) (.not (.ex j (.not (.read index))))

theorem marker (ans suffix:List Bool) (v:Fin k→ℕ) (j:Term k):
    let all_:=Tagged.pairWord ans suffix
    (header j).holds v (memory all_) all_.length ↔ j.eval v=ans.length:=by
  let a:=ans.length;let bs:=Tagged.pairWord ans suffix;let m:=memory bs
  have fmt:bs=List.replicate a true++([false]++(ans++suffix)):=by simp only [bs,Tagged.pairWord,Fields.unary,a,List.append_assoc]
  have first:Segment bs 0 (List.replicate a true):=⟨[],[false]++(ans++suffix),fmt,rfl⟩
  have zero:Segment bs a [false]:=⟨List.replicate a true,ans++suffix,fmt,List.length_replicate⟩
  have flags (i:ℕ) (hi:i<a):m (i:ℕ)=true:=by
    have h:=segment_bit first i (by simpa only [List.length_replicate] using hi)
    simpa only [Nat.zero_add,List.getElem_replicate] using h
  have stop:m (a:ℕ)=false:=by simpa only [Nat.add_zero] using segment_bit zero 0 (by decide)
  have width:a<bs.length:=by have t:=segment_bound zero;change a+1≤bs.length at t;omega
  change (¬(j.eval v<bs.length ∧ m (j.eval v)=true)) ∧
      (¬∃i<j.eval v,¬(index.eval (extend v i)<bs.length ∧ m (index.eval (extend v i))=true)) ↔ j.eval v=a
  simp only [index_value]
  constructor
  · rintro ⟨h,old⟩
    by_cases small:j.eval v<a
    · exact False.elim (h ⟨small.trans width,flags _ small⟩)
    by_cases same:j.eval v=a
    · exact same
    · exact False.elim (old ⟨a,by omega,fun e=>Bool.false_ne_true (stop.symm.trans e.2)⟩)
  · rintro eq;rw [eq];refine ⟨fun h=>Bool.false_ne_true (stop.symm.trans h.2),?_⟩
    rintro ⟨i,hi,off⟩;exact off ⟨hi.trans width,flags i hi⟩

def core (hk:k≤252) (v:Fin k→ℕ) (xs:List Bool):List Bool:=
  (RawFamily.header v k le_rfl++xs.map RawFamily.Token.payload).flatMap (NativeGraphFrame.bytes hk)
theorem split_file (hk:k≤252) (v:Fin k→ℕ) (xs:List Bool):
    Fields.bits (RawFamily.binarySource hk v xs)=core hk v xs++NativeGraphFrame.bytes hk .end_:=by
  rw [RawFamily.binarySource,NativeGraphFrame.exact_bytes,RawFamily.file,List.flatMap_append,List.flatMap_singleton];rfl
theorem extension (hk:k≤252) (v:Fin k→ℕ) (xs ys:List Bool):
    Fields.bits (RawFamily.binarySource hk v (xs++ys))=core hk v xs++(ys.flatMap (fun b=>NativeGraphFrame.bytes hk (.payload b))++NativeGraphFrame.bytes hk .end_):=by
  rw [split_file];simp only [core,List.map_append,List.flatMap_append,List.flatMap_map,List.append_assoc]

theorem segment_view {xs ys:List Bool} {a:ℕ} (s:Segment xs a ys):view (memory xs) a ys.length=ys:=by
  rw [view_ofFn];apply List.ext_getElem
  · simp
  · intro j _ hj;simpa only [List.getElem_ofFn] using segment_bit s j hj

end Paper7.QuadraticVerifier.BackdoorCount.PairAppend
#print axioms Paper7.QuadraticVerifier.BackdoorCount.PairAppend.marker

