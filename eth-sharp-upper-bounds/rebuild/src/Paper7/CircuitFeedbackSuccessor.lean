import Paper7.CircuitFeedbackDiscover

namespace Paper7.CircuitBlocks.Feedback.Successor
open NormalBarrier.SparseRecognition CapacityPatternsFinite

/-- Bits are stored most significant first. Clear the suffix below the
rightmost zero that can be set within the remaining weight budget. -/
def move : ℕ→List Bool→Bool×List Bool
  | _,[]=>(false,[])
  | k,b::bs=>
    let tail_:=move (k-b.toNat) bs
    let can:=!b && decide (0<k)
    (tail_.1 || can,(if tail_.1 then b else can)::tail_.2)

def next_ (k:ℕ) (xs:List Bool):Option (List Bool):=
  if (move k xs).1 then some (move k xs).2 else none

theorem length_move (k:ℕ) (bs:List Bool):(move k bs).2.length=bs.length:=by
  induction bs generalizing k with | nil=>rfl | cons b bs ih=>simp only [move,List.length_cons,ih]

theorem quiet (k:ℕ) (bs:List Bool) (out:(move k bs).1=false):(move k bs).2=List.replicate bs.length false:=by
  induction bs generalizing k with
  | nil=>rfl
  | cons b bs ih=>
    change ((move (k-b.toNat) bs).1 || (!b && decide (0<k)))=false at out
    obtain ⟨rest,here⟩:=Bool.or_eq_false_iff.mp out
    simp only [move,rest,Bool.false_eq_true,if_false,here,List.length_cons,List.replicate_succ,ih _ rest]

theorem false_step (k:ℕ) (xs:List Bool):
    next_ k (false::xs)=match next_ k xs with
    | some y=>some (false::y)
    | none=>if 0<k then some (true::List.replicate xs.length false) else none:=by
  cases e:(move k xs).1 with
  | true=>simp [next_,move,e]
  | false=>by_cases h:0<k <;>simp [next_,move,e,quiet k xs e,h]

theorem true_step (k:ℕ) (xs:List Bool):
    next_ (k+1) (true::xs)=(next_ k xs).map (true::·):=by
  cases e:(move k xs).1 <;>simp [next_,move,e]

theorem at_zero (xs:List Bool):next_ 0 xs=none:=by
  have no_:(move 0 xs).1=false:=by induction xs with | nil=>rfl | cons x xs ih=>simp [move,ih]
  simp [next_,no_]

def order : ℕ→ℕ→List (List Bool)
  | 0,_=>[[]]
  | n+1,0=>[List.replicate (n+1) false]
  | n+1,k+1=>(order n (k+1)).map (false::·) ++ (order n k).map (true::·)

theorem word_length (n k:ℕ) (s:List Bool) (mem_:s∈order n k):s.length=n:=by
  induction n generalizing k s with
  | zero=>simp only [order,List.mem_singleton] at mem_;rw [mem_];rfl
  | succ n ih=>
    cases k with
    | zero=>simp only [order,List.mem_singleton] at mem_;rw [mem_,List.length_replicate]
    | succ k=>
      rcases List.mem_append.mp mem_ with a|b
      · rcases List.mem_map.mp a with ⟨t,m,rfl⟩;rw [List.length_cons,ih _ _ m]
      · rcases List.mem_map.mp b with ⟨t,m,rfl⟩;rw [List.length_cons,ih _ _ m]

theorem order_length (n k:ℕ):(order n k).length=volume n k:=by
  have count (ids:List (Fin n)) (b:ℕ):(order ids.length b).length=(small ids b).length:=by
    induction ids generalizing b with
    | nil=>simp [order,small]
    | cons j ids ih=>cases b <;>simp [order,small,ih]
  simpa only [List.length_finRange,small_length] using count (List.finRange n) k

inductive Route (step:α→Option α):Option α→List α→Option α→Prop
  | stop (s):Route step s [] s
  | tick {x xs next last_}:step x=next→Route step next xs last_→Route step (some x) (x::xs) last_

theorem Route.append {f:α→Option α} (P:Route f a xs b) (Q:Route f b ys c):Route f a (xs++ys) c:=by
  induction P with
  | stop=>exact Q
  | tick eq _ ih=>exact .tick eq (ih Q)

theorem Route.convert {f:α→Option α} {g:β→Option β} (P:Route f a xs b) (val_:α→β) (lift_:Option α→Option β)
    (some_:∀x,lift_ (some x)=some (val_ x)) (action:∀x∈xs,g (val_ x)=lift_ (f x)):
    Route g (lift_ a) (xs.map val_) (lift_ b):=by
  induction P with
  | stop=>exact .stop _
  | @tick x tail_ next last_ eq _ ih=>
    rw [some_,List.map_cons];exact .tick ((action x (List.mem_cons_self ..)).trans (congrArg lift_ eq))
      (ih (fun z hz=>action z (List.mem_cons_of_mem _ hz)))

theorem whole (n k:ℕ):Route (next_ k) (some (List.replicate n false)) (order n k) none:=by
  induction n generalizing k with
  | zero=>exact .tick (by simp [next_,move]) (.stop _)
  | succ n ih=>
    cases k with
    | zero=>exact .tick (at_zero _) (.stop _)
    | succ k=>
      let bridge:Option (List Bool)→Option (List Bool)
        | some x=>some (false::x)
        | none=>some (true::List.replicate n false)
      have front:Route (next_ (k+1)) (some (false::List.replicate n false)) ((order n (k+1)).map (false::·)) (some (true::List.replicate n false)):=
        (ih (k+1)).convert (false::·) bridge (fun _=>rfl) (by
          intro x hx;rw [false_step];cases e:next_ (k+1) x with
          | some y=>rfl
          | none=>simp only [Nat.zero_lt_succ,if_true,word_length n (k+1) x hx];rfl)
      have back:Route (next_ (k+1)) (some (true::List.replicate n false)) ((order n k).map (true::·)) none:=
        (ih k).convert (true::·) (Option.map (true::·)) (fun _=>rfl) (fun x _=>true_step k x)
      exact front.append back

end Paper7.CircuitBlocks.Feedback.Successor
#print axioms Paper7.CircuitBlocks.Feedback.Successor.whole
#print axioms Paper7.CircuitBlocks.Feedback.Successor.order_length

