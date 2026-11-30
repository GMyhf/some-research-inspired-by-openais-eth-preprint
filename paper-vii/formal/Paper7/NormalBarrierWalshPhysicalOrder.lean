import Paper7.NormalBarrierQuotientWalsh

/-! For the ordinary Walsh tape pass, the next remaining input coordinate
divides the current table into two contiguous halves. Interleaving each sum
and difference makes the next coordinate contiguous at the following pass.
The final file is in the ordinary lexicographic order of all frequencies. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape
open QuadraticVerifier TraceSlices FastWalsh
open scoped BigOperators

def cube : (n:ℕ)→List (X n)
  | 0=>[0]
  | n+1=>(cube n).map (Fin.cons 0)++(cube n).map (Fin.cons 1)
def table (fs:List (X n→ℤ)):List ℤ:=(cube n).flatMap (fun x=>fs.map (fun f=>f x))
def mix (f:X (n+1)→ℤ) (b:F) (x:X n):ℤ:=
  if b=0 then f (Fin.cons 0 x)+f (Fin.cons 1 x) else f (Fin.cons 0 x)-f (Fin.cons 1 x)
def expand (fs:List (X (n+1)→ℤ)):=fs.flatMap (fun f=>[mix f 0,mix f 1])
def pairs (fs:List (X (n+1)→ℤ)):List (ℤ×ℤ):=(cube n).flatMap
  (fun x=>fs.map (fun f=>(f (Fin.cons 0 x),f (Fin.cons 1 x))))
theorem cube_size (n:ℕ):(cube n).length=2^n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [cube,List.length_append,List.length_map,ih,pow_succ];omega
theorem table_split (fs:List (X (n+1)→ℤ)):table fs=(pairs fs).map Prod.fst++(pairs fs).map Prod.snd:=by
  simp [table,cube,pairs,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]
theorem next_table (fs:List (X (n+1)→ℤ)):
    table (expand fs)=(pairs fs).flatMap (fun xy=>[xy.1+xy.2,xy.1-xy.2]):=by
  simp [table,expand,pairs,List.flatMap_assoc,List.map_flatMap,List.flatMap_map,mix]
theorem same_size (fs:List (X (n+1)→ℤ)):(pairs fs).length=2^n*fs.length:=by
  unfold pairs
  have lens (xs:List (X n)):(xs.flatMap (fun x=>fs.map (fun f=>(f (Fin.cons 0 x),f (Fin.cons 1 x))))).length=xs.length*fs.length:=by
    induction xs with
    | nil=>simp
    | cons x xs ih=>simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,one_mul,Nat.add_comm]
  rw [lens,cube_size]

theorem frequency (f:X (n+1)→ℤ) (b:F) (v:X n):coefficient (mix f b) v=coefficient f (Fin.cons b v):=by
  let a:=(tabulate n (fun x=>f (Fin.cons 0 x))).1
  let c:=(tabulate n (fun x=>f (Fin.cons 1 x))).1
  have ah (x:X n):get a x=f (Fin.cons 0 x):=(reads n _).1 x
  have ch (x:X n):get c x=f (Fin.cons 1 x):=(reads n _).1 x
  have h:get (Table.node a c)=f:=by
    funext x;rcases field_zero_or_one (x 0) with z|o
    · rw [FastWalsh.get,if_pos z,ah,←z];exact congrArg f (Fin.cons_self_tail x)
    · have nz:x 0≠0:=by rw [o];decide
      rw [FastWalsh.get,if_neg nz,ch,←o];exact congrArg f (Fin.cons_self_tail x)
  have step_:=FastWalsh.step a c (Fin.cons b v)
  rw [h] at step_;rw [step_]
  simp only [Fin.cons_zero,Function.comp_def,Fin.cons_succ,coefficient,ah,ch]
  by_cases z:b=0
  · simp only [mix,z,if_true,add_mul,Finset.sum_add_distrib]
  · simp only [mix,z,if_false,sub_mul,Finset.sum_sub_distrib]

def passes : (n:ℕ)→List (X n→ℤ)→List ℤ
  | 0,fs=>table fs
  | n+1,fs=>passes n (expand fs)
theorem transform (n:ℕ) (fs:List (X n→ℤ)):passes n fs=fs.flatMap (fun f=>(cube n).map (coefficient f)):=by
  induction n with
  | zero=>
    induction fs with
    | nil=>rfl
    | cons f fs ih=>
      have z:(0:X 0)=default:=Subsingleton.elim ..
      change f 0::passes 0 fs=_
      rw [ih];simp [cube,coefficient,dot,phase,z];exact congrArg f (Subsingleton.elim ..)
  | succ n ih=>
    rw [passes,ih];simp only [expand,List.flatMap_assoc,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      cube,List.map_append,List.map_map,Function.comp_def]
    have stepFun (f:X (n+1)→ℤ) (b:F):coefficient (mix f b)=fun x=>coefficient f (Fin.cons b x):=funext (frequency f b)
    simp only [stepFun]

end Paper7.NormalBarrier.QuotientRecovery.WalshTape
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.next_table
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.transform

