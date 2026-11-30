import Paper7.AlgebraBridgeOrdinaryReplies

/-! A physical sequential scan of fixed-width tagged replies. It
retains the first accepted reply while still executing a bounded
ordinary loop. Each candidate is generated from the original file
and its actual index; no candidate answers are input fields. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

structure ReplyScan where
  source:Word
  n:ℕ
  positive:0<n
  w:ℕ
  value:Fin n→Option ℕ

namespace ReplyScan
def raw (p:ReplyScan):Word:=pair p.source (pair (tally p.n) (tally p.w))
def found (p:ReplyScan) (j:ℕ):Option ℕ:=((List.finRange p.n).take j).findSome? p.value
def frame (p:ReplyScan) (j:ℕ):Word:=pair p.raw (pair (tally j) (reply p.w (p.found j)))

private theorem find_append {α:Type} (f:α→Option ℕ) (l r:List α):
    (l++r).findSome? f=(l.findSome? f).orElse (fun _=>r.findSome? f):=by
  induction l with
  | nil=>rfl
  | cons x xs ih=>cases hx:f x <;>simp [List.findSome?,hx,ih]

theorem next (p:ReplyScan) (j:Fin p.n):
    p.found (j.val+1)=if (p.found j.val).isSome then p.found j.val else p.value j:=by
  unfold found
  rw [List.take_succ_eq_append_getElem (by simpa only [List.length_finRange] using j.isLt),find_append]
  have same:(List.finRange p.n)[j.val]'(by simpa only [List.length_finRange] using j.isLt)=j:=by
    apply Fin.ext;simp
  rw [same]
  cases ((List.finRange p.n).take j.val).findSome? p.value with
  | none=>cases h:p.value j <;>simp [List.findSome?,h]
  | some k=>rfl

theorem complete (p:ReplyScan):p.found p.n=(List.finRange p.n).findSome? p.value:=by
  unfold found
  rw [List.take_of_length_le (by simp only [List.length_finRange,le_refl])]

theorem none_file:Computes raw (fun p=>reply p.w none):=by
  have dim:N raw ReplyScan.w:=(copy raw).computes.second.second
  have zero:=Words.nat_word raw ReplyScan.w (fun _=>0) (fun _=>Nat.two_pow_pos _) dim (const raw 0)
  apply ((constant raw [false]).computes.append zero).congr
  intro p
  simp only [reply,Option.isSome_none,Option.getD_none,Int.cast_zero,Nat.cast_zero,
    List.cons_append,List.nil_append]

theorem state_size (p:ReplyScan) (j:ℕ) (hj:j≤p.n):(p.frame j).length≤8*(p.raw.length+1)^1:=by
  simp only [frame,raw,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,reply_length,pow_one]
  omega

variable {α:Type} (cfg:α→ReplyScan)
abbrev Live:=Σx:α,Fin (cfg x).n
def query (p:Live cfg):Word:=pair (cfg p.1).raw (tally p.2.val)
def current (p:Live cfg):Word:=(cfg p.1).frame p.2.val

theorem step
    (entry:Computes (query cfg) (fun p=>reply (cfg p.1).w ((cfg p.1).value p.2))):
    Computes (current cfg)
      (fun p=>decide (p.2.val+1=(cfg p.1).n)::(cfg p.1).frame (p.2.val+1)):=by
  let src:=current cfg
  have file:Computes src src:=(copy src).computes
  have original_:Computes src (fun p=>(cfg p.1).raw):=file.first
  have j:N src (fun p=>p.2.val):=file.second.first
  have old:Computes src (fun p=>reply (cfg p.1).w ((cfg p.1).found p.2.val)):=file.second.second
  have flag:=old.then_ (NativeDfsLeaf.MaskFile.takeBit
    (fun p:Live cfg=>((cfg p.1).found p.2.val).isSome)
    (fun p=>NativeBinary.encode (cfg p.1).w
      ((((cfg p.1).found p.2.val).getD 0):FinitePrecision.Word (cfg p.1).w))).computes
  have candidate:Computes src (fun p=>reply (cfg p.1).w ((cfg p.1).value p.2)):=
    (original_.both j).then_ entry
  have update:Computes src (fun p=>reply (cfg p.1).w ((cfg p.1).found (p.2.val+1))):=by
    apply (Loops.choose flag old candidate).congr
    intro p
    rw [next]
    split_ifs <;>rfl
  have inc:=plus j (const src 1)
  exact ((equals inc file.first.second.first).append
    (original_.both (inc.both update))).congr (fun _=>rfl)

theorem original
    (entry:Computes (query cfg) (fun p=>reply (cfg p.1).w ((cfg p.1).value p.2))):
    Computes (fun x=>(cfg x).raw)
      (fun x=>reply (cfg x).w ((List.finRange (cfg x).n).findSome? (cfg x).value)):=by
  let src:=fun x=>(cfg x).raw
  let state:=fun x j=>(cfg x).frame j
  have start:Prints src (fun x=>state x 0):=
    (copy src).both ((constant src []).both
      (NativeValueOracle.Capped.totalize (none_file.reindex cfg)))
  have finish:Prints (fun x=>state x (cfg x).n) (fun x=>reply (cfg x).w ((cfg x).found (cfg x).n)):=
    (copy _).second.second
  have rounds (x:α):(cfg x).n≤1*((src x).length+1)^1:=by
    simp only [src,raw,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,Nat.one_mul,pow_one]
    omega
  apply (Loops.bounded src _ (fun x=>(cfg x).n) state (fun x=>(cfg x).positive)
    8 1 (fun x j hj=>state_size (cfg x) j hj) 1 1 rounds start finish (step cfg entry)).congr
  intro x
  rw [complete]

end ReplyScan
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.ReplyScan.original
