import BinaryRadixRun

namespace SharpETH.GeneralSender.Radix.History
set_option maxHeartbeats 1100000
open Paper7 NativeDfsControl Files NativeBinary FinitePrecision
open SharpUpper.Canonical (serial pair_length)
open SharpUpper.Canonical.Loop (computes_trajectory Computes.selectEmpty)

private theorem plen (a b : List Bool) : (pair a b).length=2*a.length+1+b.length :=
  pair_length _ _

structure State where
  seed : Digit
  slots : Nat
  waiting : List (List Bool)
  acc : List Bool

def State.meta (s : State) := pair (tally s.seed.w)
  (pair (encode (s.seed.w+1) s.seed.d) (tally s.slots))
def State.file (s : State) := pair s.meta (pair (serial s.waiting) s.acc)
def State.req (s : State) (rank : List Bool) : Request :=
  ⟨{s.seed with current:=rank},s.slots⟩
def State.next (s : State) : State :=
  match s.waiting with
  | [] => s
  | w::ws => {s with waiting:=ws,acc:=s.acc++pair (s.req w).out []}

theorem serial_cons (w : List Bool) (ws : List (List Bool)) :
    serial (w::ws)=pair w (serial ws) := by
  change SharpUpper.Canonical.pair w [] ++ serial ws = SharpUpper.Canonical.pair w (serial ws)
  simp [SharpUpper.Canonical.pair,List.append_assoc]

def State.src (s : State) := false::s.file
def State.waitFile (s : State) := serial s.waiting
def State.parts (s : State) := pair (s.waiting.headD []) (serial s.waiting.tail)
def State.expected (s : State) := (s.req (s.waiting.headD [])).out
def State.updateRaw (s : State) := pair s.meta
    (pair (serial s.waiting.tail) (s.acc++pair s.expected []))

private theorem raw : Prints State.src State.file := dropOne (fun _=>false) State.file
private theorem waiting_file : Prints State.src State.waitFile := raw.second.first

private theorem parts_printed : Prints State.src State.parts := by
  apply (waiting_file.ifEmpty (constant State.src (pair [] [])) waiting_file).congr
  rintro ⟨_,_,ws,_⟩
  cases ws with
  | nil => rfl
  | cons hd tl =>
    change (if (serial (hd::tl)).length=0 then pair [] [] else serial (hd::tl)) =
      pair hd (serial tl)
    rw [serial_cons,if_neg (by rw [plen]; omega)]

private theorem request_printed : Prints State.src (fun s=>(s.req (s.waiting.headD [])).src) := by
  have md : Prints State.src State.meta := raw.first
  exact (md.first.both (md.second.first.both parts_printed.first)).both md.second.second

private theorem expected_computed : Computes State.src State.expected := by
  let q : State→Request := fun s=>s.req (s.waiting.headD [])
  have a : Computes State.src (Request.src ∘ q) := Prints.computes request_printed
  have b : Computes (Request.src ∘ q) (Request.out ∘ q) :=
    @Computes.reindex Request State Request.src Request.out rank_digit_producer q
  have c := @Computes.then_ State State.src (Request.src ∘ q) (Request.out ∘ q) a b
  exact c

private theorem framed_computed : Computes State.src (fun s=>pair s.expected []) :=
  expected_computed.both (constant State.src []).computes

private theorem acc_computed : Computes State.src (fun s=>s.acc++pair s.expected []) :=
  (show Prints State.src State.acc from raw.second.second).computes.append framed_computed

private theorem tail_computed : Computes State.src (fun s=>serial s.waiting.tail) :=
  (show Prints State.src (fun s=>serial s.waiting.tail) from parts_printed.second).computes

private theorem update_computed : Computes State.src State.updateRaw :=
  (show Prints State.src State.meta from raw.first).computes.both (tail_computed.both acc_computed)

private theorem commit_exact (s : State) :
    (if s.waitFile.length=0 then s.file else s.updateRaw) = s.next.file := by
  rcases s with ⟨seed,slots,ws,a⟩
  cases ws with
  | nil => rfl
  | cons hd tl =>
    change (if (serial (hd::tl)).length=0 then _ else _) = _
    rw [if_neg (by rw [serial_cons,plen]; omega)]
    rfl

private theorem stop_printed : Prints State.src (fun s=>[s.waiting.isEmpty]) := by
  apply (waiting_file.ifEmpty (constant State.src [true]) (constant State.src [false])).congr
  rintro ⟨seed,slots,ws,a⟩
  cases ws with
  | nil => rfl
  | cons hd tl =>
    change (if (serial (hd::tl)).length=0 then [true] else [false]) = [false]
    rw [if_neg (by rw [serial_cons,plen]; omega)]

theorem history_step :
    Computes State.src (fun s=>s.waiting.isEmpty::s.next.file) :=
  stop_printed.computes.append (Computes.congr
    (SharpUpper.Canonical.Loop.Computes.selectEmpty waiting_file.computes raw.computes update_computed)
    commit_exact)

def advance (s : State) : Nat → State
  | 0 => s
  | j+1 => (advance s j).next

theorem output_length (x : Request) : x.out.length=x.slots*(2*x.digit.w+1) := by
  rw [rank_output]
  unfold serial
  induction x.slots with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.flatMap_append,List.length_append,ih]
    simp only [List.map_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [pair_length,BitStream.low_length]
    simp only [List.length_nil,Nat.add_zero,Nat.succ_mul]

def State.rowCost (s : State) := 2*(s.slots*(2*s.seed.w+1))+1

theorem history_sem (s : State) (j : Nat) :
    (advance s j).meta=s.meta ∧ (advance s j).seed=s.seed ∧ (advance s j).slots=s.slots ∧
    (advance s j).waiting=s.waiting.drop j ∧
    (advance s j).acc=s.acc++serial ((s.waiting.take j).map (fun w=>(s.req w).out)) := by
  induction j with
  | zero => simp [advance,serial]
  | succ j ih =>
    obtain ⟨hm,hs,hp,hw,ha⟩ := ih
    let t := advance s j
    have dr : s.waiting.drop (j+1)=(s.waiting.drop j).tail := by rw [←List.drop_drop]; simp
    have old : s.waiting.take (j+1)=s.waiting.take j ++ (s.waiting.drop j).take 1 := by
      rw [List.take_add]
    change t.next.meta=s.meta ∧ t.next.seed=s.seed ∧ t.next.slots=s.slots ∧
      t.next.waiting=s.waiting.drop (j+1) ∧ t.next.acc=_
    cases e:t.waiting with
    | nil =>
      have z : s.waiting.drop j=[] := hw.symm.trans e
      rw [dr,old,z]
      simp only [List.tail_nil,List.take_nil,List.append_nil]
      have st : t.next=t := by simp [State.next,e]
      rw [st]
      exact ⟨hm,hs,hp,e,ha⟩
    | cons w ws =>
      have z : s.waiting.drop j=w::ws := hw.symm.trans e
      rw [dr,old,z]
      have st : t.next={t with waiting:=ws,acc:=t.acc++pair (t.req w).out []} := by
        simp [State.next,e]
      rw [st]
      refine ⟨hm,hs,hp,rfl,?_⟩
      change t.acc++pair (t.req w).out [] = _
      have q : t.req w=s.req w := by unfold State.req; rw [hs,hp]
      rw [q,ha]
      simp [serial,List.flatMap_append,List.append_assoc]
      rfl

theorem recorded_size (s : State) (rs : List (List Bool)) :
    (serial (rs.map (fun w=>(s.req w).out))).length=rs.length*s.rowCost := by
  induction rs with
  | nil => simp [serial]
  | cons w ws ih =>
    rw [List.map_cons,serial_cons]
    change (SharpUpper.Canonical.pair _ _).length = _
    rw [pair_length,output_length,ih,List.length_cons,Nat.succ_mul ws.length s.rowCost]
    unfold State.rowCost State.req
    simp only
    omega

theorem waiting_bound (ws : List (List Bool)) : ws.length≤(serial ws).length := by
  induction ws with
  | nil => simp [serial]
  | cons w ws ih => rw [serial_cons,plen]; simp only [List.length_cons]; omega

theorem file_bound (s : State) (j : Nat) :
    (advance s j).file.length ≤ s.file.length+j*s.rowCost := by
  obtain ⟨hm,_,_,hw,ha⟩ := history_sem s j
  have rem : (serial (s.waiting.drop j)).length≤(serial s.waiting).length := by
    have e : serial (s.waiting.take j)++serial (s.waiting.drop j)=serial s.waiting := by
      conv_rhs => rw [←List.take_append_drop j s.waiting]
      simp only [serial,List.flatMap_append]
    rw [←e,List.length_append]
    omega
  have o : (serial ((s.waiting.take j).map (fun w=>(s.req w).out))).length≤j*s.rowCost := by
    rw [recorded_size,List.length_take]
    exact Nat.mul_le_mul_right _ (min_le_left _ _)
  simp only [State.file,plen,hm,hw,ha,List.length_append]
  omega

theorem run_history :
    Computes State.file (fun s=>(advance s (s.waiting.length+1)).file) := by
  apply computes_trajectory (fun s : State=>s.waiting.length+1) (fun s j=>(advance s j).file)
    (fun _=>Nat.zero_lt_succ _) (B:=16) (e:=3)
  · intro s
    rw [advance]
    have h := waiting_bound s.waiting
    have l : (serial s.waiting).length≤s.file.length := by simp only [State.file,plen]; omega
    have h1 : s.waiting.length+1≤s.file.length+1 := Nat.add_le_add_right (h.trans l) 1
    have h2 : s.file.length+1≤(s.file.length+1)^3 := Nat.le_self_pow (by decide) _
    omega
  · intro s j hj
    rw [advance]
    let L := s.file.length+1
    have ext := waiting_bound s.waiting
    have bounds : s.seed.w≤L ∧ s.slots≤L ∧ s.waiting.length+1≤L := by
      simp only [L,State.file,State.meta,plen,tally,List.length_replicate,encode_length]
      omega
    have ll : 1≤L := by dsimp [L]; omega
    have rc : s.rowCost≤7*(L*L) := by
      have h := Nat.mul_le_mul bounds.2.1 (show 2*s.seed.w+1≤3*L by omega)
      unfold State.rowCost
      nlinarith
    have est := Nat.mul_le_mul (hj.trans bounds.2.2) rc
    have f := file_bound s j
    have p1 : L≤L^3 := Nat.le_self_pow (by decide) L
    change _ ≤ 16*L^3
    calc
      _ ≤ s.file.length+j*s.rowCost := f
      _ ≤ L+L*(7*(L*L)) := Nat.add_le_add (Nat.le_succ _) est
      _ ≤ _ := by nlinarith
  · apply (history_step.reindex (fun p : Σ s : State,Fin (s.waiting.length+1)=>advance p.1 p.2.val)).congr
    intro s
    change (advance s.1 s.2.val).waiting.isEmpty :: _ = _
    have eq : (advance s.1 s.2.val).waiting.isEmpty=decide (s.2.val+1=s.1.waiting.length+1) := by
      rw [(history_sem _ _).2.2.2.1]
      have hj := s.2.isLt
      cases e:s.1.waiting.drop s.2.val with
      | nil =>
        have l := congrArg List.length e
        simp [List.length_drop] at l
        simp [show s.2.val=s.1.waiting.length by omega]
      | cons w ws =>
        have l := congrArg List.length e
        simp [List.length_drop] at l
        simp [show s.2.val≠s.1.waiting.length by omega]
    rw [eq]
    rfl

structure Batch where
  candidate : Digit
  slots : Nat
  accepted : List (List Bool)

def Batch.boot (x : Batch) : State := ⟨x.candidate,x.slots,x.candidate.current::x.accepted,[]⟩
def Batch.src (x : Batch) := pair x.boot.meta (pair x.candidate.current (serial x.accepted))
def Batch.out (x : Batch) := serial (x.boot.waiting.map (fun w=>(x.boot.req w).out))

theorem actual_batch : Computes Batch.src Batch.out := by
  have file := copy Batch.src
  have rows : Prints Batch.src (fun x=>serial x.boot.waiting) :=
    file.second.congr (fun x=> (serial_cons x.candidate.current x.accepted).symm)
  have setup : Prints Batch.src (fun x=>x.boot.file) :=
    file.first.both (rows.both (constant Batch.src []))
  apply (setup.computes.then_ (run_history.reindex Batch.boot)).then_
  have p : Prints (fun x : Batch=>(advance x.boot (x.boot.waiting.length+1)).file)
      (fun x=>(advance x.boot (x.boot.waiting.length+1)).acc) := (copy _).second.second
  apply p.computes.congr
  intro x
  have t := (history_sem x.boot (x.boot.waiting.length+1)).2.2.2.2
  rw [List.take_of_length_le (by omega)] at t
  exact t

#print axioms history_step
#print axioms output_length
#print axioms history_sem
#print axioms recorded_size
#print axioms run_history
#print axioms actual_batch
end SharpETH.GeneralSender.Radix.History
