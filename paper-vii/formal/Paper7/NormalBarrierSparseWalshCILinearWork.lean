import Paper7.NormalBarrierSparseWalshCIWorkIterate

/-! The charged round is affine in the number of compressed addresses
and the size of the sparse state, jointly. The coefficient is an
explicit positive polynomial in the public word and seed parameters. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Work

def symbolicTop (N b J : ℕ) := ((6*b+1)*N+1)*(2*J+4)+(b+2)*N+N+1

def symbolicCandidate (N w b H J : ℕ) :=
  1+N*(guessCap w J+(guessCap w J+J+H+b+2)+w+2)+symbolicTop N b J

def symbolicScore (N q b J : ℕ) := 1+q*(1+N*(J+1+2)+2)+(b+2)*N+q+1

def symbolicRound (N k q w b H J : ℕ) :=
  let K:=symbolicCandidate N w b H (J+b+3)
  let V:=K+packCap q w b H (3*k) (1+2*w*(3*k))+symbolicScore N q b (J+b+3)+1
  packCap q w b H k (1+2*w*k)+(q+1)*(V+1)+K+pruneCap w (3*k) (1+2*w*(3*k))+q+1

theorem symbolic_price (q w b k H J : ℕ) :
    roundCap q w b k H J=symbolicRound (2^b) k q w b H J := rfl

theorem linear_round (q w b k H J : ℕ) (fits : k≤2^b) :
    roundCap q w b k H J≤2^b*symbolicRound 1 1 q w b H J := by
  set N:=2^b
  let G:=fun n=>symbolicRound n n q w b H J
  have diagonal : roundCap q w b k H J≤G N := by
    rw [symbolic_price]
    change symbolicRound N k q w b H J≤symbolicRound N N q w b H J
    simp only [symbolicRound,packCap,pruneCap]
    gcongr
  have affine : G N+N*G 0=N*G 1+G 0 := by
    simp only [G,symbolicRound,symbolicTop,symbolicCandidate,symbolicScore,packCap,pruneCap,guessCap]
    ring
  have nonzero : 0<N:=Nat.two_pow_pos _
  have bot : G 0≤N*G 0:=Nat.le_mul_of_pos_left _ nonzero
  change _≤N*G 1;omega

theorem polynomial_round (q w b H J p : ℕ) (qp : q≤p) (wp : w≤p) (bp : b≤p) (hp : H≤p) (jp : J≤p) :
    symbolicRound 1 1 q w b H J≤symbolicRound 1 1 p p p p p := by
  simp only [symbolicRound,symbolicTop,symbolicCandidate,symbolicScore,packCap,pruneCap,guessCap]
  gcongr

theorem degree_round (p : ℕ) : symbolicRound 1 1 p p p p p≤1000*(p+1)^5 := by
  simp only [symbolicRound,symbolicTop,symbolicCandidate,symbolicScore,packCap,pruneCap,guessCap]
  ring_nf
  omega

end Paper7.NormalBarrier.SparseWalshCI.Work
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.linear_round
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.degree_round
