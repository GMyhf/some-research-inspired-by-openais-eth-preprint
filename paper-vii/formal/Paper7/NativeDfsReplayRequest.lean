import Paper7.NativePhysicalStreamFile
import Paper7.CircuitBlocksLocalRequests
import Paper7.NativeFamilyGuardTemplate

/-! A standard finite binary input supplies all numerical dimensions
and every RAM payload bit to the replay loader. The two-register
encoding is computed from those fields by one fixed finite printer. -/
namespace Paper7.NativeDfsReplayExport.Request
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitBlocks CircuitBlocks.Boundary.BlockEntry CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream QuadraticVerifier.RankReduction.Physical

def base (k:ℕ):Term k:=(NativeFamilyGuard.parameters k).plus (.constant 1)
def number (k:ℕ):Term k:=PackedReplay.codeTerm (base k) k Term.var
def limit (L:Term k):Term k:=(base k).plus ((number k).plus (L.plus (.constant 1)))
def plan (L:Term k):Plan k:=.seq (tag (base k) .dimension) (.seq (tag (number k) .rank)
  (expand (fun b=>Relay.bits (.data b)) (interval (.constant 0) L)))

theorem value (v:Fin k→ℕ):(number k).eval v=PackedReplay.code ((base k).eval v) k v:=
  PackedReplay.code_value _ _ _ _
theorem small (v:Fin k→ℕ) (i:Fin k):v i<(base k).eval v:=Nat.lt_succ_of_le (NativeFamilyGuard.parameters_bound v i)

theorem rows_ (L:Term k) (v:Fin k→ℕ) (xs:List Bool) (len:xs.length=L.eval v):
    text_ ((limit L).eval v) (memory xs) (L.eval v) (plan L) v=
      Relay.binary (request ((base k).eval v) ((number k).eval v) xs):=by
  let U:=(limit L).eval v;let h:=L.eval v
  have bounds:U=(base k).eval v+((number k).eval v+(h+1)):=rfl
  have one:=tag_ (base k) .dimension U (memory xs) h v (by omega)
  have two:=tag_ (number k) .rank U (memory xs) h v (by omega)
  have payload:=interval_ (.constant 0) L U v (memory xs) h (by change h≤U;omega) (by change 0+h≤h;omega)
  change text_ U (memory xs) h (interval (.constant 0) L) v=view (memory xs) 0 h at payload
  have bytes:view (memory xs) 0 h=xs:=by rw [show h=xs.length from len.symm];exact memory_view xs
  change text_ U _ h (plan L) v=_
  rw [plan,text_,text_,one,two,expanded,payload,bytes]
  simp only [Relay.binary,request,List.flatMap_append,List.flatMap_map]

theorem printed (hk:k≤252) (L:Term k):
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun z=>C*(z+1)^e) ∧
    ∀(v:Fin k→ℕ) (xs:List Bool),xs.length=L.eval v→
      f (RawFamily.binarySource hk v xs)=Fields.word (Relay.binary (request ((base k).eval v) ((number k).eval v) xs)):=by
  obtain ⟨D,o,f,C,e,prep,bytes⟩:=NativePhysicalSlots.Stream.physical hk .empty (plan L) (limit L) L
  refine ⟨D,o,f,C,e,prep,?_⟩;intro v xs len
  have pos:0<(limit L).eval v:=by change 0<(base k).eval v+((number k).eval v+(L.eval v+1));omega
  have file:=bytes v xs pos
  change Fields.bits (f (RawFamily.binarySource hk v xs))=text_ _ (memory xs) _ _ _ at file
  rw [rows_ L v xs len] at file
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word file)

end Paper7.NativeDfsReplayExport.Request
#print axioms Paper7.NativeDfsReplayExport.Request.printed
