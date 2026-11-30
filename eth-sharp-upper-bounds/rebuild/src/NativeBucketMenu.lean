import NativeBucketEnvelope
import TrackGather

namespace SharpETH.Compact.NativeBucket.Width.Menu
open Paper7 NativeDfsControl.Files ReductionLanguages
open SharpUpper.Canonical (serial pair_length)
open ActualTrack
open scoped BigOperators

abbrev W := List Bool
def Selection.tagged (s : Selection) :=
  pair (tally s.b.g) (pair (tally s.b.h) s.out)

theorem stage : Computes Selection.src Selection.tagged := by
  let a := copy Selection.src
  exact a.second.first.second.first.computes.both
    (a.second.first.second.second.computes.both actual_envelope)

structure Request where
  g : Nat
  h : Nat
  d : Nat

def Request.file (r : Request) : W :=
  pair (tally r.g) (pair (tally r.h) (tally r.d))

structure Base where
  q : NativeIncidenceEnvelope.Query
  J : Nat
  pos : 0<J

def Base.file (a : Base) : W := pair (tally a.J) a.q.input

def selection (a : Base) (r : Request) : Selection :=
  ⟨⟨a.q,a.J,r.g,r.h,a.pos⟩,r.d⟩

def singleRequest (u : Base × Request) := pair u.1.file u.2.file

def singleRow (u : Base × Request) := pair (Selection.tagged (selection u.1 u.2)) []

theorem request_exec : Computes singleRequest singleRow := by
  let p := copy singleRequest
  have prep : Prints singleRequest (fun u=>(selection u.1 u.2).src) :=
    p.second.second.second.both
      ((p.first.first.both (p.second.first.both p.second.second.first)).both p.first.second)
  exact (prep.computes.then_ (stage.reindex (fun u : Base × Request=>selection u.1 u.2)))
    |>.both (constant singleRequest []).computes

def frames (rs : List Request) : W := serial (rs.map Request.file)

private theorem plen (a b : W) : (pair a b).length=2*a.length+1+b.length :=
  pair_length a b

private theorem frame_cons (r : Request) (rs : List Request) :
    frames (r::rs)=pair r.file (frames rs) := by
  simp [frames,serial,NativeSupportNormalize.pair_cat]

private theorem frame_nil (rs : List Request) : (frames rs).length=0 ↔ rs=[] := by
  cases rs with
  | nil => simp [frames,serial]
  | cons r rs => simp [frame_cons,plen]

structure Cursor where
  a : Base
  todo : List Request
  acc : W

def Cursor.src (s : Cursor) := pair s.a.file (pair (frames s.todo) s.acc)
def dummy : Request := ⟨0,0,0⟩
def Cursor.request (s : Cursor) := s.todo.headD dummy
def Cursor.next (s : Cursor) :=
  if s.todo.isEmpty then s else
    Cursor.mk s.a s.todo.tail (s.acc++singleRow (s.a,s.request))

theorem menu_step : Computes (fun s : Cursor=>false::s.src)
    (fun s=>s.todo.isEmpty::s.next.src) := by
  let src := fun s : Cursor=>false::s.src
  let p : Prints src Cursor.src := dropOne (fun _=>false) Cursor.src
  let f := p.second.first
  have tag : Prints src (fun s=>[s.todo.isEmpty]) := by
    apply (f.ifEmpty (constant src [true]) (constant src [false])).congr
    intro s
    change (if (frames s.todo).length=0 then [true] else [false])=[s.todo.isEmpty]
    cases h:s.todo with
    | nil => simp [frames,serial]
    | cons r rs =>
      have z : (frames (r::rs)).length≠0 := fun e=>List.cons_ne_nil r rs ((frame_nil _).mp e)
      rw [if_neg z];rfl
  have row : Prints src (fun s=>pair s.request.file (frames s.todo.tail)) := by
    apply (f.ifEmpty (constant src (pair dummy.file [])) f).congr
    intro s
    change (if (frames s.todo).length=0 then _ else frames s.todo)=_
    cases h:s.todo with
    | nil => simp [h,Cursor.request,frames,serial]
    | cons a as =>
      have z : (frames (a::as)).length≠0 := fun e=>List.cons_ne_nil a as ((frame_nil _).mp e)
      rw [if_neg z];simp [h,Cursor.request,frame_cons]
  have b := (p.first.both row.first).computes.then_ (request_exec.reindex (fun s : Cursor=>(s.a,s.request)))
  have out := p.first.computes.both (row.second.computes.both (p.second.second.computes.append b))
  apply (tag.computes.append (SharpUpper.Canonical.Loop.Computes.selectEmpty f.computes p.computes out)).congr
  intro s
  change s.todo.isEmpty::(if (frames s.todo).length=0 then s.src else
    pair s.a.file (pair (frames s.todo.tail) (s.acc++singleRow (s.a,s.request)))) = _
  cases s with
  | mk a ts acc =>
    cases ts with
    | nil => rfl
    | cons r rs =>
      have z : (frames (r::rs)).length≠0 := fun e=>List.cons_ne_nil r rs ((frame_nil _).mp e)
      rw [if_neg z];rfl

structure Job where
  a : Base
  requests : List Request

def Job.src (u : Job) := pair u.a.file (frames u.requests)
def Job.out (u : Job) := u.requests.flatMap (fun r=>singleRow (u.a,r))
def Job.state (u : Job) (j : Nat) : Cursor :=
  ⟨u.a,u.requests.drop j,(u.requests.take j).flatMap (fun r=>singleRow (u.a,r))⟩

private theorem advance (u : Job) (j : Nat) : (u.state j).next=u.state (j+1) := by
  by_cases h:j<u.requests.length
  · have e := List.drop_eq_getElem_cons h
    have he : (u.state j).todo.isEmpty=false := by change (u.requests.drop j).isEmpty=false;rw [e];rfl
    rw [Cursor.next,if_neg (by simp [he])]
    change Cursor.mk u.a (u.requests.drop j).tail
      ((u.requests.take j).flatMap _ ++ singleRow (u.a,(u.requests.drop j).headD dummy))=_
    rw [e,Job.state,List.take_succ_eq_append_getElem h,List.flatMap_append,List.flatMap_singleton]
    rfl
  · have le := Nat.le_of_not_gt h
    have he : (u.state j).todo.isEmpty=true := by
      change (u.requests.drop j).isEmpty=true
      rw [List.drop_eq_nil_iff.mpr le];rfl
    rw [Cursor.next,if_pos he]
    simp [Job.state,List.drop_eq_nil_iff.mpr le,List.drop_eq_nil_iff.mpr (Nat.le_succ_of_le le),
      List.take_of_length_le le,List.take_of_length_le (Nat.le_succ_of_le le)]

private theorem frame_num (rs : List Request) : rs.length≤(frames rs).length := by
  induction rs with
  | nil => simp
  | cons r rs ih => rw [frame_cons,plen,List.length_cons];omega

private theorem frame_drop (rs : List Request) (j : Nat) :
    (frames (rs.drop j)).length≤(frames rs).length := by
  induction rs generalizing j with
  | nil => simp
  | cons r rs ih =>
    cases j with
    | zero => exact le_rfl
    | succ j =>
      rw [List.drop_succ_cons,frame_cons,plen]
      exact (ih j).trans (Nat.le_add_left ..)

private theorem frame_item (rs : List Request) (r : Request) (h : r∈rs) :
    r.file.length≤(frames rs).length := by
  induction rs with
  | nil => simp at h
  | cons x xs ih =>
    rw [frame_cons,plen]
    rcases List.mem_cons.mp h with e|yes
    · subst x;omega
    · have q:=ih yes;omega

private theorem flat_bound {A : Type} (l : List A) (f : A→W) (c : Nat)
    (h : ∀a∈l,(f a).length≤c) : (l.flatMap f).length≤l.length*c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (as.length*c)]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih (fun x m=>h x (List.mem_cons_of_mem _ m)))

open SharpUpper.Canonical.Loop (computes_trajectory)

theorem menu_all : Computes Job.src Job.out := by
  let N := fun (u : Job)=>u.requests.length+1
  let tr := fun (u : Job) j=>(u.state j).src
  have step : Computes (fun p : Σ u,Fin (N u)=>false::tr p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::tr p.1 (p.2.val+1)) := by
    apply (menu_step.reindex (fun p : Σ u,Fin (N u)=>p.1.state p.2.val)).congr
    intro ⟨u,j⟩
    change (u.state j.val).todo.isEmpty::(u.state j.val).next.src=_
    rw [advance]
    congr 1
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq]
    change u.requests.drop j.val=[] ↔ _
    rw [List.drop_eq_nil_iff]
    have hj:=j.isLt
    dsimp [N] at *;omega
  obtain ⟨A,d,sz⟩ := request_exec.size_bound
  let price := fun q : Nat=>q+1+q*(A*(4*(q+1))^d)
  have poly : PolyBound price := by
    dsimp [price]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant |
      apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨B,e,cap⟩ := poly
  have run := computes_trajectory N tr (fun _=>Nat.zero_lt_succ _) (B:=B) (e:=e)
    (by
      intro u
      have f := frame_num u.requests
      have ss : (tr u 0).length=2*u.a.file.length+1+(2*(frames u.requests).length+1) := by
        simp only [tr,Job.state,Cursor.src,List.drop_zero,List.take_zero,List.flatMap_nil,plen,List.length_nil,Nat.add_zero]
      have h : N u≤(tr u 0).length+1 := by dsimp [N];omega
      exact h.trans ((Nat.le_add_right _ _).trans (cap (tr u 0).length)))
    (by
      intro u j _
      let q := (tr u 0).length
      have eq : q=2*u.a.file.length+1+(2*(frames u.requests).length+1) := by
        simp only [q,tr,Job.state,Cursor.src,List.drop_zero,List.take_zero,List.flatMap_nil,
          plen,List.length_nil,Nat.add_zero]
      have k : (u.requests.take j).length≤q := by
        have f:=frame_num u.requests
        have b : (u.requests.take j).length≤u.requests.length := by simp
        omega
      have list_bound : ∀r∈u.requests.take j,(singleRow (u.a,r)).length≤A*(4*(q+1))^d := by
        intro r m
        have length_ := frame_item _ _ (List.mem_of_mem_take m)
        have fit : (singleRequest (u.a,r)).length+1≤4*(q+1) := by
          simp only [singleRequest,plen];omega
        exact (sz (u.a,r)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit _))
      have L : ((u.requests.take j).flatMap (fun r=>singleRow (u.a,r))).length≤q*(A*(4*(q+1))^d) := by
        calc
          _ ≤ (u.requests.take j).length*(A*(4*(q+1))^d) := by
            exact flat_bound _ _ _ list_bound
          _ ≤ _ := Nat.mul_le_mul_right _ k
      have rest := frame_drop u.requests j
      have p : (tr u j).length≤price q := by
        simp only [tr,Job.state,Cursor.src,plen,price];omega
      exact p.trans (cap q)) step
  have start : Prints Job.src (fun u=>tr u 0) :=
    (copy Job.src).first.both ((copy Job.src).second.both (constant Job.src []))
  let finish := copy (fun u=>tr u (N u))
  apply (start.computes.then_ run |>.then_ finish.second.second.computes).congr
  intro u
  dsimp only [tr,Job.state,Job.out]
  rw [List.take_of_length_le (Nat.le_succ _)]

/-- One selected mode has exactly one request per pair, in a single
    common row-major order. The scheduler must produce this arrangement;
    the physical menu collector itself works on all supplied streams. -/
def scheduled (a : Base) (d : Fin a.J × Fin a.J → Nat) : List Request :=
  ((List.finRange a.J).product (List.finRange a.J)).map
    (fun q=>⟨q.1.val,q.2.val,d q⟩)

def sAt (a : Base) (d : Fin a.J × Fin a.J → Nat) (q : Fin a.J × Fin a.J) : Selection :=
  selection a ⟨q.1.val,q.2.val,d q⟩

theorem mode_budget (a : Base) (d : Fin a.J × Fin a.J → Nat) (K : Nat)
    (hlegal : ∀ q, d q≤(sAt a d q).b.Ngh)
    (hc : ∑ q, d q≤K) :
    (∑ q, (sAt a d q).width) ≤ a.J*a.J+
      Nat.log 2 (((∑ q, (sAt a d q).b.Ngh)+K).choose K) := by
  simpa only [Selection.width,Selection.count,Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using
    (wire_budget (Finset.univ : Finset (Fin a.J × Fin a.J))
      (fun q=>(sAt a d q).b.Ngh) d K (fun q _=>hlegal q) hc)

#print axioms mode_budget
#print axioms menu_all
#print axioms menu_step
#print axioms stage
#print axioms request_exec
end SharpETH.Compact.NativeBucket.Width.Menu