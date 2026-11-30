import Paper7.NativeGraphQueryAssembly

/-! From original endpoint pointers, the independent row and column
bits, and the actual algebra and address bytes, one fixed ordinary
machine produces the exact canonical thirteen-field packet source. -/
namespace Paper7.NativeGraphQuery
open NativeGraphLabels NativeGraphMeasure NativeGraphTrial NativeGraphProgram NativeGraphWriter NativePhysicalSlots.Packing NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Stream NativeBinary
open NativePacketPublicSource ModeLabels SelectedRows FinitePrecision NativePackets Polynomial
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial

theorem ordinary_bytes:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃A b:ℕ,PrintsWithin D o F (fun n=>A*(n+1)^b) ∧
    ∀(v:Fin 14→ℕ) (x:Fin (v 0)→Fin (v 1)) (y:Fin (v 0)→Fin (v 2)) (Y X:Fin (v 0)→Bool) (pay tail_:List Bool),
    let P:=packets (graphTag x y (v 3));let xs:=originalBits (rawEdges x y Y X) pay tail_
    pay.length=algebraSize v→tail_.length=exponentSize v P→v 7<v 3→W (v 3)≤v 0+1→P≤3*v 0→
    F (RawFamily.binarySource (by decide:14≤252) v xs)=RawFamily.binarySource (by decide:13≤252) (counts v P) (pay++(bytes_ x y (v 3) Y X++tail_)):=by
  obtain ⟨D,o,f,A,b,pf,meas⟩:=measure_file
  obtain ⟨M,q,g,C,d,pg,render⟩:=physical (by decide:19≤252) compute script base cap
  obtain ⟨Z,z,price⟩:=composed pf pg
  refine ⟨call D o M,Preparation.slot o q,g∘f,Z,z,price,?_⟩;intro v x y Y X pay tail_
  dsimp only;intro plen alen axis words_ density
  let xs:=originalBits (rawEdges x y Y X) pay tail_;let t:=observed v
  have size:0<base.eval t:=by rw [show base.eval t=size_ v from measured_size v];exact (Nat.zero_le _).trans_lt (every v 0)
  simp only [Function.comp_apply];rw [meas v xs words_ axis.le]
  have out:=(render t (pre v xs) size).trans (assembled_file v x y Y X pay tail_ plen alen axis words_ density)
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word out).trans (Fields.word_bits _))

noncomputable def original (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a E V B K:ℕ} (arg:NativeWords.Word (NativeOrder.Coeff f ell) w) (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool)
    (p:Fin (packets (graphTag x y a))) (d:Fin a) (g:Fin 64) (β:Address (symbols (labels (graphTag x y a)) d) d.val K)
    (t:Word (a+1)) (q i:ℕ):Input:=
  let v:=given E V B a w ell n d.val K p.val g.val t.val q i
  RawFamily.binarySource (by decide:14≤252) v (originalBits (rawEdges x y Y X) (payloadFile f hm degree arg)
    (addressFile (labels (graphTag x y a)) d β w.size))

theorem physical_source:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃A b:ℕ,PrintsWithin D o F (fun n=>A*(n+1)^b) ∧
    ∀(f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a E V B K:ℕ} (arg:NativeWords.Word (NativeOrder.Coeff f ell) w) (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool)
    (p:Fin (packets (graphTag x y a))) (d:Fin a) (g:Fin 64) (β:Address (symbols (labels (graphTag x y a)) d) d.val K)
    (t:Word (a+1)) (q i:ℕ),W a≤E+1→packets (graphTag x y a)≤3*E→
    F (original f hm degree arg x y Y X p d g β t q i)=
      graphSource f hm degree arg (placement (graphTag x y a)) Y X (labels (graphTag x y a)) p d g β t q i:=by
  obtain ⟨D,o,F,A,b,price,convert⟩:=ordinary_bytes
  refine ⟨D,o,F,A,b,price,?_⟩;intro f hm n degree w ell a E V B K arg x y Y X p d g β t q i words_ density
  let v:=given E V B a w ell n d.val K p.val g.val t.val q i;let tag:=graphTag x y a
  let pay:=payloadFile f hm degree arg;let ex:=addressFile (labels tag) d β w.size
  have psize:pay.length=algebraSize v:=(payload_layout f hm degree arg (memory pay) (memory_view pay)).1
  have asize:ex.length=exponentSize v (packets tag):=by
    change (addressFile _ _ _ _).length=packets tag*(2*2^d.val)*K*w.size
    rw [addressFile,NativeSourceProduct.exponent_length,pow_succ'];ring
  have h:=convert v x y Y X pay ex psize asize d.isLt words_ density
  apply h.trans;apply congrArg (RawFamily.binarySource (by decide:13≤252) (counts v (packets tag)))
  exact congrArg (pay++·) (List.append_assoc ..)

end Paper7.NativeGraphQuery
#print axioms Paper7.NativeGraphQuery.physical_source
