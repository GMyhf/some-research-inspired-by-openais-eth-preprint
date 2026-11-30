import Paper7.DNNFOriginalPublicOriginMarker
import Paper7.DNNFOriginalPublicOriginExecution
import Paper7.DNNFOriginalPublicOriginDecode

/-! One uniform machine starts with just the original file and produces
the entire actual ordinal matrix. The normalized rows it describes
are exactly the rows of the sparse source compiler. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.OriginExecution
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter
open SourceTape SourceTape.BagSource Paper7.NativeArithmeticFile

def device (F : Family 3):=Sequential.machine (Preset.machine (stamps F)) (paired F) (startControl F)
def original (F : Family 3) (xs : List Raw.Input):=Sequential.leftState (startControl F) (bare F xs)

theorem event_limit (s : Shape (Fin m)) (cnf : CNF (Fin m)) :
    (preorder s).length≤(PrefixFile.payload s cnf).length:=by
  let ps:=Raw.data s cnf
  let ys:=(ps.map Raw.tag).map Scan.Item.token
  have seen:=List.length_filterMap_le PrefixFile.pick ys
  rw [show ys.filterMap PrefixFile.pick=preorder s from PrefixFile.from_raw s cnf] at seen
  simp only [ys,List.length_map] at seen
  apply seen.trans
  have budget:=PrefixFile.token_bound ps
  change (Raw.data s cnf).length≤((Raw.data s cnf).flatMap Raw.original).length at budget
  rw [Raw.actual] at budget;exact budget

def size (s : Shape (Fin m)) (cnf : CNF (Fin m)) (w : ℕ):=(PrefixFile.payload s cnf).length+addressWidth m+w+1
theorem fee (s : Shape (Fin m)) (cnf : CNF (Fin m)) (w : ℕ):
    setupCost s cnf w+3≤100*(size s cnf w+1)^2 ∧ roof s w≤size s cnf w:=by
  let N:=size s cnf w
  let L:=(PrefixFile.payload s cnf).length
  let a:=addressWidth m
  have l : L≤N:=by dsimp [N,size,L];omega
  have digit_: a≤N:=by dsimp [N,size,a];omega
  have ws:w≤N:=by dsimp [N,size];omega
  have E:=(event_limit s cnf).trans l
  constructor
  · change 3*(a+w+L)+(2*a+2*w+3*L+L*(7*a+30))+6+4*(preorder s).length+5+3≤100*(N+1)^2
    calc
      _ ≤ 3*(N+N+N)+(2*N+2*N+3*N+N*(7*N+30))+6+4*N+5+3:=by gcongr
      _ ≤ _:=by ring_nf;omega
  · unfold roof;rw [PrefixFile.counts];exact max_le E ws

def measuredOutput (F : Family 3) (raw : List Raw.Input) (t : ℕ) (z : ℤ):=
  (run (device F) (original F raw) t).tape (memoryLane F) z (recvB.slot 0)
def ended (F : Family 3) (raw : List Raw.Input) (t : ℕ):=
  (device F).table.get (code (read (run (device F) (original F raw) t)))=none

theorem preset_finished (words : Fin k→Option (Fin B→Bool)) (C : Config 1 k B) (start : C.register 0=false) :
    (Preset.machine words).table.get (code (read (run (Preset.machine words) C 1)))=none:=by
  have jump : run (Preset.machine words) C 1=Preset.paint words C:=Preset.one _ _ start
  rw [jump];exact Preset.stopped words C

theorem raw_family (F : Family 3) : ∃C e : ℕ,∀{m : ℕ} (s : Shape (Fin m)) (cnf : CNF (Fin m)) (w : ℕ),
    let raw:=PrefixFile.envelope s cnf w
    let xs:=postorder s
    ∃t,t≤C*(size s cnf w+1)^e ∧
      (∀z,measuredOutput F raw t z=Interpreter.rows 0 (Streaming.sym false xs) (F.rows (dims xs.length w)) z) ∧ ended F raw t:=by
  obtain ⟨B,d,all_⟩:=carry F
  refine ⟨100+B,max 2 d,?_⟩;intro m s cnf w
  let raw:=PrefixFile.envelope s cnf w
  let T:=size s cnf w+1
  let C:=bare F raw
  obtain ⟨u,hu,val,halt⟩:=all_ s cnf w
  have one : run (Preset.machine (stamps F)) C 1=Preset.paint (stamps F) C:=Preset.one _ C rfl
  have ret : (Preset.machine (stamps F)).table.get (code (read (run (Preset.machine (stamps F)) C 1)))=none:=preset_finished _ C rfl 
  have entry_ : Sequential.transfer (startControl F) (run (Preset.machine (stamps F)) C 1)=markedInput F raw:=
    (congrArg (Sequential.transfer (startControl F)) one).trans (marked F raw)
  obtain ⟨t,ht,stop,done_⟩:=Sequential.joined (Preset.machine (stamps F)) (paired F) (startControl F) (startControl F)
    C 1 u (markedInput F raw) _ ret entry_ rfl halt
  refine ⟨t,?_,fun z=>(congrArg (fun R=>Config.tape R (memoryLane F) z (recvB.slot 0)) done_).trans (val z),stop⟩
  have price:=fee s cnf w
  have monotone:=Nat.pow_le_pow_left (Nat.succ_le_succ price.2) d
  have pos : 0<T:=Nat.zero_lt_succ _
  have d_ : T^d≤T^(max 2 d):=Nat.pow_le_pow_right pos (Nat.le_max_right ..)
  have two_: T^2≤T^(max 2 d):=Nat.pow_le_pow_right pos (Nat.le_max_left ..)
  have first_:=Nat.mul_le_mul_left 100 two_
  have other:=Nat.mul_le_mul_left B (monotone.trans d_)
  change B*(roof s w+1)^d≤B*T^(max 2 d) at other
  change t≤(100+B)*(T^(max 2 d));rw [Nat.add_mul]
  have a : setupCost s cnf w+3≤100*T^2:=price.1
  omega

def origins : Family 3:=Origins.Memory.program Origins.Memory.zero (.var 1) (.var 1)

theorem normalized_operands : ∃C e : ℕ,∀{m : ℕ} (s : Shape (Fin m)) (cnf : CNF (Fin m)) (w : ℕ),
    let xs:=postorder s
    let raw:=PrefixFile.envelope s cnf w
    ∃t,t≤C*(size s cnf w+1)^e ∧ ended origins raw t ∧
      ∀{I : Type} {a : ℕ} (data : ℕ→SiteData I a w),
      (Origins.fromMemory xs w (measuredOutput origins raw t) xs.length).map (Origins.fields data)=
        Origins.flatRows (originalPlan s (fun i=>data (Origins.ordinal s 0 i))):=by
  obtain ⟨C,e,poly⟩:=raw_family origins
  refine ⟨C,e,?_⟩;intro m s cnf w
  let xs:=postorder s
  let v:=dims xs.length w
  obtain ⟨t,ht,mem,stop⟩:=poly s cnf w
  refine ⟨t,ht,stop,?_⟩;intro I a data
  apply Origins.original_records
  intro u hu h hh j hj
  apply (mem _).trans
  apply Origins.Memory.at_cell Origins.Memory.zero (.var 1) (.var 1) v (Streaming.sym false xs) (Origins.source xs) _ _ u h j hu hh hj
  · change 0+xs.length≤xs.length;omega
  · intro i _;change Streaming.sym false xs ((0+i:ℕ):ℤ)=Origins.source xs i
    simp [Streaming.sym,Origins.source]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.OriginExecution
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.OriginExecution.normalized_operands
