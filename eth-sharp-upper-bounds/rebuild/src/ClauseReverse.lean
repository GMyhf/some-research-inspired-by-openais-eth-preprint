import ClauseBinaryAddress

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (takeBit)
open SharpUpper.Canonical.Loop (computes_trajectory)

private theorem plen (a b : List Bool) : (pair a b).length=2*a.length+1+b.length :=
  SharpUpper.Canonical.pair_length _ _

def ReverseState := List Bool × List Bool
def reverseFrame (s : ReverseState) := pair s.1 s.2
def reverseAt (x : List Bool) (j : Nat) : ReverseState :=
  (x.drop j,(x.take j).reverse)

def revNext (s : ReverseState) : ReverseState :=
  match s.1 with
  | [] => s
  | b::bs => (bs,b::s.2)

theorem rev_next (x : List Bool) (j : Nat) :
    revNext (reverseAt x j) = reverseAt x (j+1) := by
  have dr : x.drop (j+1)=(x.drop j).tail := by rw [←List.drop_drop]; simp
  have ta : x.take (j+1)=x.take j++(x.drop j).take 1 := by rw [List.take_add]
  unfold revNext reverseAt
  rw [dr,ta]
  cases e : x.drop j with
  | nil => simp
  | cons b bs => simp

theorem reverse_tick :
    Prints (fun s : ReverseState=>false::reverseFrame s)
      (fun s=>s.1.isEmpty::reverseFrame (revNext s)) := by
  let src := fun s : ReverseState=>false::reverseFrame s
  have all : Prints src reverseFrame := dropOne (fun _=>false) reverseFrame
  have word : Prints src (fun s=>s.1) := all.first
  have ready : Prints src (fun s=>(s.1.headD false)::s.1.tail) := by
    apply (word.ifEmpty (constant src [false]) word).congr
    intro ⟨l,a⟩
    cases l <;> rfl
  have tail_ := ready.then_ (dropOne (fun s : ReverseState=>s.1.headD false) (fun s=>s.1.tail))
  have b := ready.then_ (takeBit (fun s : ReverseState=>s.1.headD false) (fun s=>s.1.tail))
  have mark : Prints src (fun s=>[s.1.isEmpty]) := by
    apply (word.ifEmpty (constant src [true]) (constant src [false])).congr
    intro ⟨l,a⟩
    cases l <;> rfl
  have step : Prints src (fun s=>reverseFrame (revNext s)) := by
    apply (word.ifEmpty all (tail_.both (b.append all.second))).congr
    intro ⟨l,a⟩
    cases l <;> rfl
  exact mark.append step

theorem actual_reverse : Computes (fun w : List Bool=>w) (fun w=>w.reverse) := by
  let n := fun w : List Bool=>w.length+1
  let tr := fun w : List Bool=>fun j : Nat => reverseFrame (reverseAt w j)
  have start : Prints (fun w : List Bool=>w) (fun w=>tr w 0) :=
    (copy _).both (constant (fun w : List Bool=>w) [])
  have step : Computes (fun p : Σ w : List Bool, Fin (n w)=>false::tr p.1 p.2.val)
      (fun p=>decide (p.2.val+1=n p.1)::tr p.1 (p.2.val+1)) := by
    apply (reverse_tick.reindex (fun p : Σ w : List Bool, Fin (n w)=>reverseAt p.1 p.2.val)).computes.congr
    intro p
    change (p.1.drop p.2.val).isEmpty :: reverseFrame (revNext (reverseAt p.1 p.2.val)) = _
    rw [rev_next]
    have u := p.2.isLt
    suffices h : (p.1.drop p.2.val).isEmpty=decide (p.2.val+1=n p.1) by exact congrArg₂ List.cons h rfl
    dsimp [n] at u ⊢
    cases e:p.1.drop p.2.val with
    | nil =>
      have z := congrArg List.length e
      simp [List.length_drop] at z
      simp [show p.2.val=p.1.length by omega]
    | cons b bs =>
      have z := congrArg List.length e
      simp [List.length_drop] at z
      simp [show p.2.val≠p.1.length by omega]
  have go := @computes_trajectory (List Bool) n tr (fun _=>Nat.zero_lt_succ _) 4 1
    (by
      intro w
      simp only [n,tr,reverseFrame,reverseAt,List.drop_zero,List.take_zero,List.reverse_nil,plen,List.length_nil, pow_one]
      omega)
    (by
      intro w j _
      simp only [tr,reverseFrame,reverseAt,List.drop_zero,List.take_zero,List.reverse_nil,
        plen,List.length_drop,List.length_reverse,List.length_take,List.length_nil,pow_one]
      omega) step
  have finish : Prints (fun w=>tr w (n w)) (fun w=>w.reverse) := by
    apply (copy (fun w : List Bool=>tr w (n w))).second.congr
    intro w
    change (w.take (w.length+1)).reverse = w.reverse
    rw [List.take_of_length_le (by omega)]
  exact start.computes.then_ (go.then_ finish.computes)

#print axioms actual_reverse
end SharpETH.GeneralSender.ClauseBank
