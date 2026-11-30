import Paper7.NormalBarrierSparseWalshCITapeAffineFile
import Paper7.NormalBarrierSparseWalshCITapeLocalBatch
import Paper7.NormalBarrierSparseWalshCITapeMeasureBank
import Paper7.NormalBarrierSparseWalshCICircuit
import Paper7.NativeGraphOriginalSize

/-! The original gate evaluator runs at every recorded matrix/point
request. The machine obtains each assignment by the ordinary binary
affine transducer and applies the real topological circuit checker. -/
namespace Paper7.NormalBarrier.SparseWalshCI.TapeQueries
open QuadraticVerifier QuotientRecovery BinaryModulus.Physical RankReduction.Tape
open TapeAffine Storage Condenser TraceSlices CircuitEncoding
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Request where
  n : ℕ
  b : ℕ
  c : Circuit (Fin n)
  point : X b
  mat : Fin n→X b
  bias : X n
def blob (r : Request) := file_ r.point r.mat r.bias
def gates (r : Request) := ExplicitFile.word r.c
def src (r : Request) := Files.pair (gates r) (blob r)
def value (r : Request) := predicate r.c (affine r.point r.mat r.bias)
def output (r : Request) := [value r]
def local_ (r : Request) : TapeAffine.Job:=⟨r.n,r.b,r.point,r.mat,r.bias⟩
def job_ (r : Request) : Predicate.Evaluation:=⟨r.n,r.c,fun i=>bit (affine r.point r.mat r.bias i)⟩

theorem evaluates : Prints src output := by
  have a:Prints src (fun r=>ShiftVector.bytes (affine r.point r.mat r.bias)):=
    (snd_ gates blob).then_ (TapeAffine.printed.reindex local_)
  have b:Prints src (Predicate.evaluationSource ∘ job_):=(fst_ gates blob).both a
  exact b.then_ (Predicate.original.reindex job_)

def width (c : Circuit (Fin n)) (b : ℕ) := 2*(ExplicitFile.word c).length+8*(n+b+(b+(n*b+n))+1)+1
theorem src_size (r : Request) : (src r).length=width r.c r.b := by
  simp only [src,NativeDfsLeaf.Product.pair_size,blob,TapeAffine.file_,rawSource,Fields.bits,List.length_ofFn,
    NativeGraphQuery.wire_size,TapeAffine.packet,List.length_append,ShiftVector.size,TapeAffine.grid]
  have field_:NativeGraphQuery.fieldSum (dims r.n r.b) 2 le_rfl=r.n+r.b:=by
    change 0+r.n+r.b=_;omega
  rw [field_];rfl

noncomputable def bias (f : Option (Fin v)) : X v := match f with | none=>0 | some i=>unit i

theorem affine_matrix (M : Blocks v m d) (f : Option (Fin v)) (a : X (m*d)) :
    affine a (bitColumn M) (bias f)=matrixAddress M f a := by
  funext i;cases f <;> simp [TapeAffine.affine,bias,matrixAddress,backward,add_comm]

theorem projects (w b : ℕ) : ∀(a:X b) (u:Fin (prepare w).width→X b) (y:X (prepare w).width),
    affine a (fun i j=>(prepare w).project (fun r=>u r j) i) ((prepare w).project y)=
      (prepare w).project (affine a u y) := by
  let P:Padding w→Prop:=fun p=>∀(a:X b) (u:Fin p.width→X b) (y:X p.width),
    TapeAffine.affine a (fun i j=>p.project (fun r=>u r j) i) (p.project y)=p.project (TapeAffine.affine a u y)
  change P (prepare w)
  unfold prepare
  split <;> exact fun _ _ _=>rfl

noncomputable def request_ (c : Circuit (Fin w)) (M : Blocks (prepare w).width m d) (f : Option (Fin (prepare w).width)) (a : X (m*d)) : Request :=
  ⟨w,m*d,c,a,fun i j=>(prepare w).project (fun r=>bitColumn M r j) i,(prepare w).project (bias f)⟩

theorem point (c : Circuit (Fin w)) (M : Blocks (prepare w).width m d) (f : Option (Fin (prepare w).width)) (a : X (m*d)) :
    value (request_ c M f a)=extended (predicate c) (matrixAddress M f a) := by
  unfold value request_;rw [projects,affine_matrix];rfl

noncomputable def queries (c : Circuit (Fin w)) (bank : Vector (Blocks (prepare w).width m d) q) :=
  (WalshTape.cube (m*d)).flatMap fun a=>(TapeMeasure.channels q (prepare w).width).map fun tf=>
    request_ c (bank[tf.1.val]'tf.1.isLt) tf.2 a
noncomputable def bits_ (c : Circuit (Fin w)) (bank : Vector (Blocks (prepare w).width m d) q) :=
  (WalshTape.cube (m*d)).flatMap fun a=>(TapeMeasure.channels q (prepare w).width).map fun tf=>
    extended (predicate c) (matrixAddress (bank[tf.1.val]'tf.1.isLt) tf.2 a)

theorem values (c : Circuit (Fin w)) (bank : Vector (Blocks (prepare w).width m d) q) :
    (queries c bank).map value=bits_ c bank := by
  simp [queries,bits_,List.map_flatMap,List.map_map,Function.comp_def,point]

theorem uniform_length (c : Circuit (Fin w)) (bank : Vector (Blocks (prepare w).width m d) q)
    (r : Request) (h : r∈queries c bank) : (src r).length=width c (m*d) := by
  obtain ⟨_,_,mbr⟩:=List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩:=List.mem_map.mp mbr
  exact src_size _

theorem number (c : Circuit (Fin w)) (bank : Vector (Blocks (prepare w).width m d) q) :
    (queries c bank).length=2^(m*d)*(q*((prepare w).width+1)) := by
  let K:=TapeMeasure.channels q (prepare w).width
  let job:=fun (a:X (m*d)) (tf:Fin q×Option (Fin (prepare w).width))=>request_ c (bank[tf.1.val]'tf.1.isLt) tf.2 a
  have aux (xs : List (X (m*d))) : (xs.flatMap (fun a=>K.map (job a))).length=xs.length*K.length := by
    induction xs with | nil=>simp | cons a xs ih=>simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul];omega
  exact (aux _).trans (congrArg₂ (·*·) (WalshTape.cube_size _) (TapeMeasure.channel_length ..))

theorem physical : ∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀(w m d q : ℕ) (c:Circuit (Fin w))
    (bank:Vector (Blocks (prepare w).width m d) q),
    let jobs:=queries c bank
    let price:=2^(m*d)*(q*((prepare w).width+1))*(K*(width c (m*d)+1)^e)+2
    ∃t≤price,FileCall.Returns D o (Fields.word (Scratch.Map.media src jobs))
      (Fields.word (Scratch.Map.records ((bits_ c bank).map (fun b=>[b])))) t price := by
  obtain ⟨D,o,K,e,all_⟩:=TapeBatch.physical src output evaluates
  refine ⟨D,o,K,e,?_⟩;intro w m d q c bank
  have ex:=all_ (queries c bank) (width c (m*d)) (fun r h=>(uniform_length c bank r h).le)
  rw [number] at ex
  have file : Scratch.Map.media output (queries c bank)=Scratch.Map.records ((bits_ c bank).map (fun b=>[b])) := by
    rw [←values,List.map_map];rfl
  rw [file] at ex
  exact ex

end Paper7.NormalBarrier.SparseWalshCI.TapeQueries
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeQueries.physical

