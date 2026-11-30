import Paper7.OrdinaryMenuCountOracleBits
import Paper7.NativeValueSpaceRelativeCount
import Paper7.OrdinaryMenuOracleCommands

/-! Inlining on an arbitrary clocked count-oracle computation. The
outer oracle machine's real tape window, elapsed time, and actual query
port determine every subsequent batch of high-digit requests. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.CountCases
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeValueOracle WordSimulation.MultiTape
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
open MainUniform Numbers NormalBarrier SpaceWindow
attribute [local irreducible] Computes Prints
set_option maxHeartbeats 1100000

theorem simulation_step {α : Type} (M : Relativized.Machine q k) (s : α→Files.Word) (T : α→ℕ)
    {L A : Files.Word→Bool} (respond : Post L id (fun q=>[A q])) :
    Post L (stepRaw M A s T) (stepped M A s T) := by
  let src := stepRaw M A s T
  let j := fun p:Visit T=>p.2.val
  let room := fun p:Visit T=>show j p+1≤radius s T p.1 by
    have := p.2.isLt;dsimp [j,radius];omega
  let w := fun p:Visit T=>win M A s T p.1 (j p)
  let tim := fun p:Visit T=>(⟨w p,j p,Nat.le_of_succ_le (room p)⟩:Timed q k)
  let query := fun p:Visit T=>(tim p).word M.port
  let needed:=fun p:Visit T=>OraclePost.readsOracle M (w p).key
  let b := fun p:Visit T=>if needed p then A (query p) else false
  have old : Prints src (fun p:Visit T=>state M A s T p.1 (j p)) := dropOne (fun _=>false) _
  have ask : Prints src query := old.second.then_ ((word_file M.port).reindex tim)
  have request:Post L src (fun p=>[A (query p)]):=Post.before ask (Common.reindex respond query)
  have check:Prints src (fun p=>[needed p]):=old.second.second.then_ ((OraclePost.reads_file M).reindex w)
  have yes : Post L src (fun p=>[b p]) := OraclePost.enabled request check
  let saved := fun p:Visit T=>Files.pair [b p] (src p)
  have back := (copy saved).second.then_ old
  have command := ((copy saved).first.both back.second.second).then_ ((rebuilt M).reindex
    (fun p:Visit T=>(b p,w p)))
  have next : Prints saved (fun p:Visit T=>(win M A s T p.1 (j p+1)).file) := by
    apply command.congr
    intro p
    exact congrArg Window.file ((OraclePost.unused M (w p) (A (query p))).trans
      (step_ok M A (Fields.word (s p.1)) (radius s T p.1) (j p) (room p)))
  have idx : Prints saved (fun p:Visit T=>tally (j p+1)) := back.second.first.successor
  have flag := Capped.totalize (equals idx.computes back.first.computes)
  exact (keep_input yes).after (flag.append (back.first.both (idx.both next))).computes

theorem inline_step {α : Type} (M : Relativized.Machine q k) (s : α→Files.Word) (T : α→ℕ)
    {L : Files.Word→Bool} {F : Input→ℕ} (hard : TableReduction L F) :
    Post L (stepRaw M (CountBits.oracle F) s T) (stepped M (CountBits.oracle F) s T) :=
  simulation_step M s T (raw_bits hard)

theorem simulation_run {L A : Files.Word→Bool} (respond : Post L id (fun q=>[A q]))
    (V : Complexity.Verifier A) :
    let T := SpaceCount.clock V
    let S := state V.device A Fields.bits T
    Prints Fields.bits (fun x=>S x 0) ∧
    Post L (TraceClock.from_ T S) (TraceClock.into T S) ∧
    Prints (fun x=>S x (T x)) (fun x=>[SpaceCount.verdict V x]) ∧
    (∀x,SpaceCount.verdict V x=true ↔ Complexity.Accept A V.device x) ∧
    ∃B e,∀x j,j≤T x→(S x j).length≤B*(x.1+1)^e := by
  let M := V.device
  let T := SpaceCount.clock V
  let R := radius Fields.bits T
  let S := state M A Fields.bits T
  have clk : Prints Fields.bits (fun x=>tally (T x)) := (SpaceCount.width_file V.coefficient V.degree).successor
  have init := initial_file M Fields.bits R (radius_file Fields.bits T clk)
    (fun x=>show (Fields.bits x).length≤(Fields.bits x).length+T x+2 by omega)
  have prep : Prints Fields.bits (fun x=>S x 0) := clk.both ((constant Fields.bits []).both init)
  have read := (copy (fun x=>S x (T x))).second.second.then_
    ((registers M.accept).reindex (fun x=>win M A Fields.bits T x (T x)))
  refine ⟨prep,simulation_step M Fields.bits T respond,read.congr ?_,SpaceCount.decided V,?_⟩
  · intro x
    change [(actual M A (Fields.word (Fields.bits x)) (T x)).register M.accept]=_
    rw [Fields.word_bits];rfl
  · let t := fun n=>V.coefficient*(n+1)^V.degree+1
    let rad := fun n=>n+t n+2
    let size := fun n=>4*t n+(2*rad n+2*V.q+V.k*(2*(10*rad n+5)+1)+2)+2
    obtain ⟨B,e,bill⟩ : PolyBound size := by
      have inputSize:PolyBound (fun n=>n+1):=PolyBound.identity.add (PolyBound.constant 1)
      have timeBound:PolyBound t:=((PolyBound.constant V.coefficient).mul (inputSize.pow V.degree)).add (PolyBound.constant 1)
      have radiusBound:PolyBound rad:=(PolyBound.identity.add timeBound).add (PolyBound.constant 2)
      have tape:=((PolyBound.constant 2).mul (((PolyBound.constant 10).mul radiusBound).add (PolyBound.constant 5))).add (PolyBound.constant 1)
      have window:=((((PolyBound.constant 2).mul radiusBound).add ((PolyBound.constant 2).mul (PolyBound.constant V.q))).add
        ((PolyBound.constant V.k).mul tape)).add (PolyBound.constant 2)
      exact (((PolyBound.constant 4).mul timeBound).add window).add (PolyBound.constant 2)
    refine ⟨B,e,fun x j hj=>le_trans ?_ (bill x.1)⟩
    have r : R x=rad x.1 := by
      change (Fields.bits x).length+T x+2=x.1+t x.1+2
      rw [show (Fields.bits x).length=x.1 from List.length_ofFn];rfl
    have z := file_bound (win M A Fields.bits T x j)
    change _≤2*R x+2*V.q+V.k*(2*(10*R x+5)+1)+2 at z
    rw [r] at z
    change j≤t x.1 at hj
    change (Files.pair (tally (t x.1)) (Files.pair (tally j) (win M A Fields.bits T x j).file)).length≤_
    simp only [Product.pair_size,tally,List.length_replicate,size]
    omega

theorem inline_run {L : Files.Word→Bool} {F : Input→ℕ} (hard : TableReduction L F)
    (V : Complexity.Verifier (CountBits.oracle F)) :
    let A := CountBits.oracle F
    let T := SpaceCount.clock V
    let S := state V.device A Fields.bits T
    Prints Fields.bits (fun x=>S x 0) ∧
    Post L (TraceClock.from_ T S) (TraceClock.into T S) ∧
    Prints (fun x=>S x (T x)) (fun x=>[SpaceCount.verdict V x]) ∧
    (∀x,SpaceCount.verdict V x=true ↔ Complexity.Accept A V.device x) ∧
    ∃B e,∀x j,j≤T x→(S x j).length≤B*(x.1+1)^e :=
  simulation_run (raw_bits hard) V

end Paper7.OrdinaryMenuPublic.CountCases
#print axioms Paper7.OrdinaryMenuPublic.CountCases.inline_step
#print axioms Paper7.OrdinaryMenuPublic.CountCases.inline_run
