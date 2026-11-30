import Paper7.PrecisionTransportSignedCircuit
import Paper7.NativePublicNumberArithmetic
import Paper7.NativeDfsFileSplit

/-! The signed and magnitude fields of the original public gate and
its two relative references determine every byte of the expanded
block. The inputs carry no relocated references. -/
noncomputable section
namespace Paper7.NativeValueOracle.IntegerFiles.Signed
open NativeBoolean NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints
def Gate.lit:Gate→Bool|.literal ..=>true|.binary ..=>false
def Gate.neg:Gate→Bool|.literal s _=>s|.binary ..=>false
def Gate.digits_:Gate→List Bool|.literal _ b=>b|.binary ..=>[]
def Gate.op:Gate→Kind|.literal ..=>.add|.binary k ..=>k
def Gate.x:Gate→ℕ|.literal ..=>0|.binary _ x _=>x
def Gate.y:Gate→ℕ|.literal ..=>0|.binary _ _ y=>y
def gateFile (g:Gate):Files.Word:=
  Files.pair [g.lit] (Files.pair [g.neg] (Files.pair g.digits_ (Files.pair (tally g.x)
    (Files.pair (tally g.y) (Files.pair [decide (g.op=.sub)] [decide (g.op=.mul)])))))
structure Query where
  B:ℕ
  s:ℕ
  g:Gate
def input_ (p:Query):Files.Word:=Files.pair (tally p.B) (Files.pair (tally p.s) (gateFile p.g))
def glyph (b:Symbol):Files.Word:=List.ofFn (digits b)
def fill (n:ℕ) (b:Files.Word):Files.Word:=(tally n).flatMap (fun _=>b)
theorem filled {α:Type} (a:α→Files.Word) (n:α→ℕ) (b:Files.Word) (h:Prints a (fun i=>tally (n i))):
    Prints a (fun i=>fill (n i) b):=h.then_ (substitute _ (fun _=>b))
theorem replicate_text {T:Type} (n:ℕ) (v:T) (f:T→Files.Word):(List.replicate n v).flatMap f=fill n (f v):=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [fill,tally,List.replicate_succ,List.flatMap_cons] at ih ⊢;rw [ih]
theorem zeros (n:ℕ):fill n (Literals.spell [.constant false])=Literals.spell (List.replicate n (.constant false)):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.replicate_succ]
    change Literals.spell [.constant false]++fill n (Literals.spell [.constant false])=Literals.spell ([.constant false]++_)
    rw [ih,Literals.appends]
theorem binary_bits (k:Kind) (a b:ℕ):Literals.spell [k.make a b]=
    fill a (glyph .tick)++glyph .divider++(fill b (glyph .tick)++glyph (.finish k)):=by
  have h:record (k.make a b)=binaryRecord k a b:=by cases k <;>rfl
  simp only [Literals.spell,BinaryCode.bits_encoded,file,List.flatMap_singleton,h,binaryRecord,List.flatMap_append,
    List.flatMap_singleton,replicate_text,glyph]
theorem index_from {T:Type} (src:T→Files.Word) (K s i:T→ℕ) (k:Prints src (fun q=>tally (K q)))
    (t:Prints src (fun q=>tally (s q))) (n:Prints src (fun q=>tally (i q))):
    Prints src (fun q=>tally (addr (K q) (s q) (i q))):=by
  let diff:=fun q=>i q-s q
  have d:=NativePublicNumbers.sub src i s n t
  have smallest:=NativePublicNumbers.sub src i diff n d
  have mul:=NativePublicNumbers.mul src K (fun q=>i q-diff q) k smallest
  apply (mul.tallyAdd d).congr;intro q;apply congrArg tally
  unfold addr;have h:i q-diff q=min (s q) (i q):=by dsimp only [diff];omega
  exact congrArg (fun v=>K q*v+(i q-s q)) h
theorem block_file:Prints input_ (fun q=>Literals.spell (block q.B q.s q.g)):=by
  let c:=copy input_;let r:=c.second.second;let tail:=r.second.second.second
  let K:=fun q:Query=>stride q.B
  have k:Prints input_ (fun q=>tally (K q)):=(NativePublicNumbers.scale input_ 3 Query.B c.first).tallyAdd (constant _ (tally 3))
  let d:=fun q:Query=>K q-1
  have d_:=NativePublicNumbers.sub input_ K (fun _=>1) k (constant _ (tally 1))
  let pen:=fun q:Query=>3*q.g.digits_.length+3
  have bLen:=r.second.second.first.length_
  have ell:Prints input_ (fun q=>tally (pen q)):=(NativePublicNumbers.scale input_ 3 _ bLen).tallyAdd (constant _ (tally 3))
  have padLit:=NativePublicNumbers.sub input_ K pen k ell
  have dat:=r.second.first.both r.second.second.first
  have lit:=dat.then_ (Literals.physical.reindex (fun q:Query=>(q.g.neg,q.g.digits_)))
  have left:=d_.tallyAdd (index_from input_ K Query.s (fun q=>q.g.x) k c.second.first tail.first)
  have right:=d_.tallyAdd (index_from input_ K Query.s (fun q=>q.g.y) k c.second.first tail.second.first)
  have ch1:=tail.second.second.first;have ch2:=tail.second.second.second
  have last_:Prints input_ (fun q=>glyph (.finish q.g.op)):=by
    apply (MaskFile.choose ch1 (constant input_ (glyph (.finish .sub))) (MaskFile.choose ch2 (constant input_ (glyph (.finish .mul))) (constant input_ (glyph (.finish .add))))).congr
    intro q;cases q.g.op <;>rfl
  have ar:=((filled input_ _ (glyph .tick) left).append (constant input_ (glyph .divider))).append
    ((filled input_ _ (glyph .tick) right).append last_)
  let z:=Literals.spell [.constant false]
  have lhs:=(filled input_ _ z padLit).append lit
  have rhs:=(filled input_ _ z d_).append ar
  apply (MaskFile.choose r.first lhs rhs).congr;intro q;rcases q with ⟨B,s,g⟩;cases g with
  | literal neg bits=>rw [block,Literals.appends,←zeros];rfl
  | binary op x y=>rw [block,Literals.appends,←zeros,binary_bits];rfl
end Paper7.NativeValueOracle.IntegerFiles.Signed
#print axioms Paper7.NativeValueOracle.IntegerFiles.Signed.block_file
