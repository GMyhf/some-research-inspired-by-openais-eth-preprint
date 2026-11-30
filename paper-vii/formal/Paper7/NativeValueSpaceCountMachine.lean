import Paper7.NativeValueSpaceIteration

/-! One ordinary machine counts all varying-length Boolean witnesses in
polynomial work space when the predicate has a polynomial-space ordinary
machine. Binary cursor overflow ends the real loop, and the extra result
bit retains the all-accepting case. -/
noncomputable section
namespace Paper7.NativeValueOracle.SpaceCount
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation
open CircuitEncoding.Code MainUniform Numbers NormalBarrier ReductionLanguages
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
set_option maxHeartbeats 1100000
variable {α:Type} (s:α→Files.Word) (N:α→ℕ) (test:Padding.Var N→Bool)
def state (a:α) (j:ℕ):Files.Word:=pair (s a)
  (pair (field (N a+1) j) (field (N a+1) (subtotal N test a j)))
abbrev Visit:=(a:α)×Fin (cycles N a)
def rawStep:=TraceClock.from_ (cycles N) (state s N test)
def emit:=TraceClock.into (cycles N) (state s N test)
def word (a:α):Files.Word:=field (N a+1) (witnesses N test a)
def input (p:Padding.Var N):Files.Word:=pair (s p.1) (List.ofFn p.2)

theorem extent (a:α) (j:ℕ):(state s N test a j).length=2*(s a).length+3*(N a+1)+2:=by
  simp only [state,Product.pair_size,field_length];omega

theorem started (measured:Prints s (fun a=>tally (N a))):Prints s (fun a=>state s N test a 0):=by
  let wide:=fun a=>N a+1
  have dims:Numbers.N s wide:=plus measured.computes (const s 1)
  have zero:Prints s (fun a=>field (wide a) 0):=Capped.totalize (RowArgument.Query.field_bits s wide (fun _=>0)
    (fun a=>Nat.two_pow_pos (wide a)) dims (const s 0))
  apply ((copy s).both (zero.both zero)).congr;intro a;simp [state,subtotal,wide]

theorem tags {β:Type} (w b:β→ℕ) (r:β→Files.Word) (fits:∀i,b i≤2^w i)
    (whole:Prints r (fun i=>field (w i+1) (b i))):Prints r (fun i=>[decide (b i=2^w i)]):=by
  let digs:=fun i=>FiniteThreshold.digits (w i+1) (b i)
  have read:=ProbeRow.bitAt r (fun i=>w i+1) digs (fun _=>0) whole (constant r [])
  apply read.congr;intro i;apply congrArg (fun x=>[x])
  change decide (2^w i≤b i)=decide (b i=2^w i)
  apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,decide_eq_true_eq];exact ⟨fun h=>Nat.le_antisymm (fits i) h,fun h=>h.ge⟩

theorem updated (measured:Prints s (fun a=>tally (N a))) (predicate:SpaceFile.Runs (input s N) (fun p=>[test p])):
    SpaceFile.Runs (rawStep s N test) (emit s N test):=by
  let raw:=rawStep s N test
  let num:=fun p:Visit N=>p.2.val
  let w:=fun p:Visit N=>N p.1
  let width:=fun p:Visit N=>w p+1
  let count_:=fun p:Visit N=>subtotal N test p.1 (num p)
  let opt:=fun p:Visit N=>test (draw N p.1 (num p))
  have old:Prints raw (fun p:Visit N=>state s N test p.1 (num p)):=dropOne (fun _=>false) _
  have src:Prints raw (fun p:Visit N=>s p.1):=old.first
  have dims:Numbers.N raw w:=(src.then_ (measured.reindex Sigma.fst)).computes
  have wide:Numbers.N raw width:=plus dims (const raw 1)
  have cursor:CNFPad.Field raw width num:=old.second.first
  have cnt:CNFPad.Field raw width count_:=old.second.second
  have room(p:Visit N):num p<2^w p:=p.2.isLt
  have cap(p:Visit N):num p+1<2^width p:=by
    change num p+1<2^(w p+1);rw [pow_succ];have:=room p;omega
  have countRoom(p:Visit N):count_ p+1<2^width p:=by have h:count_ p≤num p:=small N test p.1 (num p);have v:=cap p;omega
  have short:=CNFPad.shrink (fun p:Visit N=>Nat.le_succ (w p)) room dims wide cursor
  have actual:SpaceFile.Runs raw (fun p:Visit N=>[opt p]):=SpaceFile.then_ (SpaceFile.ordinary (src.both short))
    (SpaceFile.reindex predicate (fun p:Visit N=>draw N p.1 (num p)))
  have nextInt:CNFPad.Field raw width (fun _=>1):=Capped.totalize (RowArgument.Query.field_bits raw width (fun _=>1)
    (fun p=>by change 1<2^width p;have:=cap p;omega) wide (const raw 1))
  have inc:=CNFPad.field_add cap cursor nextInt
  have add:=CNFPad.field_add countRoom cnt nextInt
  have last_:=tags w (fun p=>num p+1) raw (fun p=>show num p+1≤2^w p from room p) inc
  let reply:=fun p:Visit N=>pair [opt p] (raw p)
  let received:=copy reply
  have countNext:Prints reply (fun p=>field (width p) (subtotal N test p.1 (num p+1))):=by
    apply (MaskFile.choose received.first (received.second.then_ add) (received.second.then_ cnt)).congr
    intro p;rw [next];cases h:opt p <;>simp only [show test (draw N p.1 (num p))=opt p from rfl,h,
      Bool.false_eq_true,if_false,if_true,Nat.add_zero,count_]
  have nextState:Prints reply (fun p:Visit N=>state s N test p.1 (num p+1)):=
    (received.second.then_ src).both ((received.second.then_ inc).both countNext)
  have joined:Prints reply (emit s N test):=(received.second.then_ last_).append nextState
  exact SpaceFile.around (copy raw) actual joined

theorem original (measured:Prints s (fun a=>tally (N a))) (predicate:SpaceFile.Runs (input s N) (fun p=>[test p])):
    SpaceFile.Runs s (word N test):=by
  obtain ⟨H,h,size_⟩:=measured.size_bound
  have poly:PolyBound (fun n=>2*n+3*(H*(n+1)^h+1)+2):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨B,e,bill⟩:=poly
  have bound(a:α) (j:ℕ) (_:j≤cycles N a):(state s N test a j).length≤B*((s a).length+1)^e:=by
    apply le_trans _ (bill _);rw [extent]
    have p:=size_ a;change (List.replicate (N a) true).length≤_ at p;rw [List.length_replicate] at p
    change _≤2*(s a).length+3*(H*((s a).length+1)^h+1)+2;omega
  have end_:Prints (fun a=>state s N test a (cycles N a)) (word N test):=by
    apply (copy (fun a=>state s N test a (cycles N a))).second.second.congr
    intro a;exact congrArg (field (N a+1)) (all_draws N test a)
  exact SpaceFile.iterate s (word N test) (cycles N) (state s N test) (fun a=>Nat.two_pow_pos _) B e bound
    (started s N test measured) end_ (updated s N test measured predicate)
end Paper7.NativeValueOracle.SpaceCount
#print axioms Paper7.NativeValueOracle.SpaceCount.updated
#print axioms Paper7.NativeValueOracle.SpaceCount.original
