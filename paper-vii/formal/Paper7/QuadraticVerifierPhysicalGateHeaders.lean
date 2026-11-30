import Paper7.QuadraticVerifierPhysicalGateListing
import Paper7.QuadraticVerifierPhysicalGatePrinter
import Paper7.CircuitLanguageResidueSegments

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation ResidueHeaders
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree

def extent (w g t b : ℕ):=w+1+(g*(6+2*b)+4*b+1+t*b)
def extentT (W G T B : Term k):=(W.plus (.constant 1)).plus (canonical W G T B).matrix_
theorem extent_value (W G T B : Term k) (v : Fin k→ℕ):(extentT W G T B).eval v=extent (W.eval v) (G.eval v) (T.eval v) (B.eval v):=by
  change W.eval v+1+(canonical W G T B).matrix_.eval v=_
  rw [(sizes W G T B v).2.2.2.1];unfold extent;omega

def HeaderMatch (m : ℤ→Bool) (N w g t B : ℕ):Prop:=extent w g t B=N ∧ Header m 0 w ∧ Header m (w+1) B ∧
  ExplicitAddress.numeric m (w+1+B+1+B) B=g

def Source.Named (s : Source w g) (W G T B : ℕ):Prop:=W=w ∧ G=g ∧ T=SelectedIndex.count s.cut ∧ B=Code.width w g
def Source.prefix_ (s : Source w g):=(listedFile s).length
def Source.tags (_s : Source w g) (m : ℤ→Bool):Prop:=
  Header m 0 w ∧ Header m (w+1) (Code.width w g) ∧
    ExplicitAddress.numeric m (w+1+Code.width w g+1+Code.width w g) (Code.width w g)=g

theorem Source.prefix_size (s : Source w g):s.prefix_=extent w g (SelectedIndex.count s.cut) (Code.width w g):=by
  have h:=(structure_ s.program s.output s.cut).2.2.2
  simp only [Source.prefix_,listedFile,List.length_append,Fields.unary,List.length_replicate,List.length_singleton,h,extent,bytes]

theorem original_headers (s : Source w g) (m : ℤ→Bool) (old : agree s.prefix_ m (memory (listedFile s))):s.tags m:=by
  let B:=Code.width w g;let C:=circuit s.program s.output
  let suffix:=Code.block B C.table++(Code.field B (Code.address C.output)++fields B (name s.cut) (SelectedIndex.count s.cut))
  let parts:List (List Bool):=[Fields.unary w,Fields.unary B,Code.field B w,Code.field B g,suffix]
  have spelling:parts.flatten=listedFile s:=by simp [parts,listedFile,file,Code.write,Fields.unary,C,circuit,B,suffix,List.append_assoc]
  have complete:view m 0 parts.flatten.length=parts.flatten:=by
    rw [spelling];exact (view_stable 0 _ s.prefix_ _ _ old (by simp [Source.prefix_])).trans (memory_view _)
  have h:=ResidueSegments.separated m 0 parts complete
  simp only [parts,List.map_cons,List.map_nil,ResidueSegments.parts,List.cons.injEq,and_true,ResidueSegments.unary_length,Code.field_length,Nat.zero_add] at h
  change Header m 0 w ∧ Header m (w+1) B ∧ ExplicitAddress.numeric m (w+1+B+1+B) B=g
  have eq:w+1+(B+1)=w+1+B+1:=by omega
  refine ⟨h.1,h.2.1,ExplicitFile.numeric_field _ _ _ _ ?_ ?_⟩
  · simpa only [eq] using h.2.2.2.1
  · have room:=Code.room w g;change w+g+2<2^B at room;omega

theorem recognized (s : Source w g) (m : ℤ→Bool) (H : s.tags m) (W G T B : ℕ):
    HeaderMatch m s.prefix_ W G T B↔s.Named W G T B:=by
  constructor
  · rintro ⟨len,A,F,out⟩
    have w_:=ExplicitFile.unique_header m 0 W w A H.1;subst W
    have b:=ExplicitFile.unique_header m (w+1) B (Code.width w g) F H.2.1;subst B
    have g_:G=g:=out.symm.trans H.2.2;rw [g_] at len ⊢
    rw [s.prefix_size] at len;unfold extent at len
    have eq:T*Code.width w g=SelectedIndex.count s.cut*Code.width w g:=by omega
    have pos:0<Code.width w g:=Nat.zero_lt_succ _
    exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_right pos eq,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩;exact ⟨s.prefix_size.symm,H⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.recognized
