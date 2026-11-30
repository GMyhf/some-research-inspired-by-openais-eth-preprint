import Paper7.NormalBarrierSparseWalshCITapeCircuitQueries
import Paper7.NormalBarrierQuotientWordRows

/-! A compact original circuit and one binary affine matrix specify
all points of a channel. A binary counter, including its actual
overflow bit, drives a fixed ordinary machine that emits the original
circuit's complete truth file without an expanded request list. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapePoint
open QuadraticVerifier RankReduction.Tape QuotientRecovery TraceSlices CircuitEncoding
open TapeAffine TapeQueries NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Collection.Stream

structure Channel where
  n : ℕ
  b : ℕ
  c : Circuit (Fin n)
  mat : Fin n→X b
  bias_ : X n

def descriptor (p : Channel) := Files.pair (ExplicitFile.word p.c) (Files.pair (tally p.b) (Files.pair (grid p.mat) (ShiftVector.bytes p.bias_)))
def rounds (p : Channel) := 2^p.b
def state_ (p : Channel) (j : ℕ) := Files.pair (descriptor p) (mask p.b j)
def req (p : Channel) (j : ℕ) : Request := ⟨p.n,p.b,p.c,WalshTape.Coordinates.big p.b j,p.mat,p.bias_⟩
def sample (p : Channel) (j : ℕ) := value (req p j)
def previous (p : Channel) : ℕ→Bool | 0=>false | j+1=>sample p j
def box (p : Channel) := payload (rounds p) (previous p) (state_ p)
def truth (p : Channel) := (List.range (rounds p)).map (sample p)
abbrev Step_ := Σp:Channel,Fin (rounds p)
def st (z : Step_) := state_ z.1 z.2.val
def input (z : Step_) := true::box z.1 z.2.val
def out (z : Step_) := true::box z.1 (z.2.val+1)

theorem verdict : Prints st (fun z=>[sample z.1 z.2.val]) := by
  let head_:=fun z:Step_=>descriptor z.1
  let cursor:=fun z:Step_=>mask z.1.b z.2.val
  let c:=fun z:Step_=>ExplicitFile.word z.1.c
  let b:=fun z:Step_=>tally z.1.b
  let m:=fun z:Step_=>grid z.1.mat
  let y:=fun z:Step_=>ShiftVector.bytes z.1.bias_
  let my:=fun z=>Files.pair (m z) (y z)
  let bmy:=fun z=>Files.pair (b z) (my z)
  have tag : Prints st head_:=fst_ head_ cursor
  have ct : Prints st c:=tag.then_ (fst_ c bmy)
  have cfg:=tag.then_ (snd_ c bmy)
  have B_:=cfg.then_ (fst_ b my)
  have rest_:=cfg.then_ (snd_ b my)
  have mat_:=rest_.then_ (fst_ m y)
  have Y:=rest_.then_ (snd_ m y)
  have N_:=Y.length_.congr (fun z=>congrArg tally (ShiftVector.size z.1.bias_))
  have bits_ : Prints st cursor:=snd_ head_ cursor
  have address : Prints st (fun z=>ShiftVector.bytes (WalshTape.Coordinates.big z.1.b z.2.val)):=
    WordRows.reverse_vector (bits_.congr (fun _=>(ShiftVector.digits ..).symm))
  let g:=fun z:Step_=>req z.1 z.2.val
  have frame_ : Prints st (blob∘g) := Files.frame st (by decide : 2≤252) (fun z=>dims z.1.n z.1.b) _
    (by intro i;fin_cases i;exact N_;exact B_) (address.append (mat_.append Y))
  exact (ct.both frame_).then_ (evaluates.reindex g)

theorem worker : Prints input out := by
  let old:=fun z:Step_=>previous z.1 z.2.val
  let last_:=fun z:Step_=>decide (z.2.val=rounds z.1)
  let m:=fun z:Step_=>mask z.1.b z.2.val
  let next_:=fun z:Step_=>mask z.1.b (z.2.val+1)
  let hit:=fun z:Step_=>decide (z.2.val+1=rounds z.1)
  let desc:=fun z:Step_=>descriptor z.1
  have body : Prints input st := ((dropOne (fun _:Step_=>true) (fun z=>box z.1 z.2.val)).then_
    (dropOne old (fun z=>last_ z::st z))).then_ (dropOne last_ st)
  have C:=body.then_ (fst_ desc m)
  have cursor:=body.then_ (snd_ desc m)
  have inc:=cursor.then_ (advanced.reindex (fun z:Step_=>(⟨z.1.b,z.2.val,z.2.isLt⟩:Cursor)))
  have flag:=inc.then_ (takeBit hit next_)
  have after_:=inc.then_ (dropOne hit next_)
  exact (constant input [true]).append ((body.then_ verdict).append (flag.append (C.both after_)))

theorem degree_le (p : Channel) : p.b≤(descriptor p).length := by
  simp only [descriptor,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate];omega

theorem widthFile : Prints descriptor (fun p=>tally p.b) := by
  let c:=fun p:Channel=>ExplicitFile.word p.c
  let b:=fun p:Channel=>tally p.b
  let m:=fun p:Channel=>Files.pair (grid p.mat) (ShiftVector.bytes p.bias_)
  exact (snd_ c (fun p=>Files.pair (b p) (m p))).then_ (fst_ b m)

theorem initial : Prints descriptor (fun p=>Exchange.Controller.source true (box p 0)) := by
  have st0 : Prints descriptor (fun p=>state_ p 0):=
    (copy descriptor).both (BinaryModulus.Physical.Slice.zeros widthFile)
  have first_:Prints descriptor (fun p=>true::box p 0):=
    ((constant descriptor [true,false,false]).append st0).congr (fun p=>by
      simp [box,payload,previous,rounds,Nat.ne_of_lt (Nat.two_pow_pos p.b)])
  exact (first_.then_ (substitute _ (fun b=>[true,b]))).append (constant descriptor [false])

theorem emits : ∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀p:Channel,
    let charge:=rounds p*(K*((descriptor p).length+1)^e)
    ∃t≤charge,FileCall.Returns D o (Fields.word (descriptor p)) (Fields.word (truth p)) t charge := by
  obtain ⟨U,u,A,a,local_⟩:=worker.computes
  let host:=Collection.Stream.decider U u
  let port:=Collection.Stream.export_ U u
  obtain ⟨D,o,C,c,first⟩:=Files.forward initial host port
  let L:=fun n:ℕ=>4*(n+1)+2
  let base:=fun n:ℕ=>A*(L n+2)^a
  let fee:=fun n:ℕ=>C*(n+1)^c+1+(116*(L n+1)+28*base n+10)+3
  have bound:PolyBound fee:=by
    dsimp only [fee,L,base]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,e,poly⟩:=bound
  refine ⟨D,o,K,e,?_⟩;intro p
  let n:=(descriptor p).length
  let N:=rounds p
  let P:=N*(K*(n+1)^e)
  have pos:0<N:=Nat.two_pow_pos _
  have room (j:ℕ) (_:j≤N) : (box p j).length≤L n := by
    simp only [box,payload,List.length_cons,state_,NativeDfsLeaf.Product.pair_size,size]
    have a_:=degree_le p;dsimp only [n,L];omega
  have work (j:ℕ) (live:j<N) : ∃t≤base n,FileCall.Returns U u (Fields.word (true::box p j))
      (Fields.word (true::box p (j+1))) t (base n) := by
    let z:Step_:=⟨p,⟨j,live⟩⟩
    obtain ⟨t,ct,ok⟩:=local_ z
    have price : A*((input z).length+1)^a≤base n := by
      apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
      change (true::box p j).length+1≤L n+2
      rw [List.length_cons];have:=room j live.le;omega
    exact ⟨t,ct.trans price,space_mono ok price⟩
  let S:=N*(116*(L n+1)+28*base n+10)+N+2
  obtain ⟨t,ct,collected⟩:=run_all U u N (L n) (base n) (base n) (previous p) (state_ p) pos room work
  have eq_:bytes N (previous p)=truth p:=rfl
  rw [eq_] at collected
  obtain ⟨z,cz,done_⟩:=first p (Fields.word (truth p)) t S collected
  have paid : C*(n+1)^c+1+S≤P := by
    calc C*(n+1)^c+1+S ≤ N*(C*(n+1)^c+1)+N*(116*(L n+1)+28*base n+10)+N*3 := by
           have lo:=Nat.le_mul_of_pos_left (C*(n+1)^c+1) pos;dsimp only [S];omega
         _ = N*fee n := by unfold fee;ring
         _ ≤ P := Nat.mul_le_mul_left N (poly n)
  change t≤S at ct
  change z≤C*(n+1)^c+1+t at cz
  exact ⟨z,by change z≤P;omega,space_mono done_ (by change max (C*(n+1)^c) S≤P;omega)⟩

end Paper7.NormalBarrier.SparseWalshCI.TapePoint
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapePoint.emits

