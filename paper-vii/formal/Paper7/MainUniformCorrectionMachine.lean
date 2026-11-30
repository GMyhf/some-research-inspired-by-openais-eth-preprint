import Paper7.MainUniformCorrectionCursor

/-! Ordinary polynomial-time unranking for one of the exact source
corrections. The input fields are n, q and a little-endian binary
rank. A full ternary cube is never stored or swept. -/
noncomputable section
namespace Paper7.MainUniform.Corrections
open NativeDfsControl NativeDfsControl.Files NativeBinary Numbers

theorem raw:Computes src (fun z=>z.1.file):=(copy src).computes.first
theorem size_:N src (fun z=>z.1.n):=raw.first
theorem width:N src w:=plus (mul (const src 2) size_) (const src 4)
theorem current_left:N src (fun z=>(cur z).left):=(copy src).computes.second.first
theorem current_q:N src allowance:=(copy src).computes.second.second.first
theorem length_:N src remLen:=minus current_left (const src 1)
theorem rank_:Words.Out src w (fun z=>(index z:ℤ)):=by
  apply (copy src).computes.second.second.second.first.congr;intro i;simp only [Int.cast_natCast];rfl
theorem prefix_:Computes src (fun z=>packed (cur z).prefix_):=(copy src).computes.second.second.second.second

theorem bits_room (z:Live):2<2^w z:=by
  have bound:2^2≤2^w z:=Nat.pow_le_pow_right (by decide) (by change 2≤2*z.1.n+4;omega)
  omega
theorem count_at (q:Live→ℕ) (limit:N src q):Words.Out src w (fun z=>(total (remLen z) (q z):ℤ)):=
  count src w remLen q (fun _=>Nat.succ_pos _) bits_room width length_ limit
theorem lower_field:Words.Out src w (fun z=>(absent z:ℤ)):=count_at allowance current_q
theorem optional_field:Words.Out src w (fun z=>(block (remLen z) (allowance z):ℤ)):=by
  have down:=count_at (fun z=>allowance z-1) (minus current_q (const src 1))
  apply (Taylor.select src w _ _ _ (equals current_q (const src 0)) (Taylor.zero_ src w width) down).congr
  intro z;dsimp only [block];simp only [decide_eq_true_eq];split_ifs <;>simp
theorem cutoff_field:Words.Out src w (fun z=>(cutoff z:ℤ)):=by
  apply (Words.arithmetic src w _ _ .add lower_field optional_field).congr;intro z
  simp only [Words.operation,cutoff,Nat.cast_add]

theorem skip:Computes src (fun z=>[decide (index z<absent z)]):=BinaryOrder.less_ src w index absent ranked_cap absent_cap rank_ lower_field
theorem low:Computes src (fun z=>[decide (index z<cutoff z)]):=BinaryOrder.less_ src w index cutoff ranked_cap cut_cap rank_ cutoff_field

theorem next_q:N src (fun z=>rest (remLen z) (allowance z) (index z)):=by
  apply (chooseN skip current_q (minus current_q (const src 1))).congr;intro z
  dsimp only;simp only [rest,tag,decide_eq_true_eq]
  by_cases h:index z<absent z
  · change index z<total (remLen z) (allowance z) at h;simp [h,absent]
  · change ¬index z<total (remLen z) (allowance z) at h;simp [h,absent]
theorem tag_eq (z:Live):tag (remLen z) (allowance z) (index z)=(if index z<absent z then none else some (decide (cutoff z ≤ index z))):=rfl
theorem symbol_:Computes src (fun z=>bits (tag (remLen z) (allowance z) (index z))):=by
  apply (Loops.choose skip (constant src [false,false]).computes
    (Loops.choose low (constant src [true,false]).computes (constant src [true,true]).computes)).congr
  intro z;dsimp only;simp only [decide_eq_true_eq,tag_eq]
  by_cases a:index z<absent z
  · simp [a,bits]
  · by_cases b:index z<cutoff z
    · simp only [if_neg a,if_pos b,decide_eq_false (Nat.not_le_of_gt b),bits]
    · simp only [if_neg a,if_neg b,decide_eq_true (Nat.le_of_not_gt b),bits]

theorem next_rank:Words.Out src w (fun z=>(residual (remLen z) (allowance z) (index z):ℤ)):=by
  have a:=Words.arithmetic src w _ _ .sub rank_ lower_field
  have b:=Words.arithmetic src w _ _ .sub rank_ cutoff_field
  apply (Taylor.select src w _ _ _ skip rank_ (Taylor.select src w _ _ _ low a b)).congr
  intro z;dsimp only [Words.operation];simp only [decide_eq_true_eq]
  by_cases h:index z<absent z
  · have tag_:tag (remLen z) (allowance z) (index z)=none:=if_pos h
    simp only [if_pos h,residual,tag_]
  · by_cases g:index z<cutoff z
    · have tag_:tag (remLen z) (allowance z) (index z)=some false:=by
        rw [tag_eq,if_neg h,decide_eq_false (show ¬cutoff z ≤ index z from Nat.not_le_of_gt g)]
      simp only [if_neg h,if_pos g,residual,tag_]
      change _=encode (w z) (((index z-absent z:ℕ):ℤ):FinitePrecision.Word (w z))
      rw [Nat.cast_sub (Nat.le_of_not_gt h)]
    · have tag_:tag (remLen z) (allowance z) (index z)=some true:=by
        rw [tag_eq,if_neg h,decide_eq_true (show cutoff z ≤ index z from Nat.le_of_not_gt g)]
      simp only [if_neg h,if_neg g,residual,tag_]
      change _=encode (w z) (((index z-cutoff z:ℕ):ℤ):FinitePrecision.Word (w z))
      rw [Nat.cast_sub (Nat.le_of_not_gt g)]

theorem step:Computes src (fun z=>decide (z.2.val+1=z.1.n)::z.1.frame (z.2.val+1)):=by
  have data_:=(raw.both (length_.both (next_q.both (next_rank.both (prefix_.append symbol_)))))
  apply ((equals length_ (const src 0)).append data_).congr;intro z
  have stop:remLen z=0 ↔ z.2.val+1=z.1.n:=by
    change (z.1.state z.2.val).left-1=0 ↔ _;rw [z.1.left_];have:=z.2.isLt;omega
  simp only [Query.frame,Query.state,Cursor.next,cur,remLen,allowance,index,w,Int.cast_natCast,
    packed,List.flatMap_append,List.flatMap_singleton,List.cons_append,List.nil_append]
  apply congrArg (fun b=>b::_)
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using stop)

theorem unrank:Computes Query.file (fun p=>packed (word p.n p.q p.r)):=by
  have begin:Prints Query.file (fun p=>p.frame 0):=by
    let f:=copy Query.file
    exact f.both (f.first.both (f.second.first.both (f.second.second.both (constant _ []))))
  have finish:Prints (fun p:Query=>p.frame p.n) (fun p=>packed (word p.n p.q p.r)):=by
    apply (copy (fun p:Query=>p.frame p.n)).second.second.second.second.congr
    exact fun p=>congrArg packed p.final_
  have rounds (p:Query):p.n≤1*(p.file.length+1)^1:=by
    simp only [Query.file,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,encode_length,Nat.one_mul,pow_one];omega
  exact Loops.bounded Query.file _ Query.n Query.frame Query.rows 16 1 workspace 1 1 rounds begin finish step

end Paper7.MainUniform.Corrections
#print axioms Paper7.MainUniform.Corrections.step
#print axioms Paper7.MainUniform.Corrections.unrank
