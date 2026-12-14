import Mathlib

/-! Half-angle substitution y = cos(4 arctan x), with x = (1+t)/2. -/
noncomputable section
namespace StableBall.Spectral

def X (t : ℝ) := (1+t)/2
def P (x : ℝ) := 1+x^2
def S (x : ℝ) := 1-x^2
def R (x : ℝ) := 4*x*S x
def Y (x : ℝ) := (S x)^2-4*x^2
def T (x : ℝ) := S x+2*x
def L (x : ℝ) := 114*(P x)^2 - 21*R x
def U (x : ℝ) := 8208*(P x)^4 + 441*(R x)^2
def V (x : ℝ) := 8208*(P x)^4 + 4347*(R x)^2
def D (x : ℝ) := L x - 42*(T x)^2
def W (x : ℝ) := 4*R x*(441*V x+4347*U x)*(T x)^2*L x - 5*D x*U x*V x
def Z (x : ℝ) := 3*(Y x)^2 - (P x)^4

def N₀ (x : ℝ) := 8*x*S x*T x*L x*Z x
def N₁ (x : ℝ) := 1600*x*S x*U x*V x*Z x
def N₂ (x : ℝ) := 16*x*S x*(Y x)^2*(D x)^2
def N₃ (x : ℝ) := 640000*x*S x*(Y x)^2*(P x)^11*(W x)^2
def N₄ (x : ℝ) := 3200*x*S x*U x*V x*(P x)^4
def Q₀ (x : ℝ) := 400*(P x)^10
def Q₁ (x : ℝ) := (T x)^5*(L x)^5
def Q₂ (x : ℝ) := 160000*(P x)^9*(T x)^2
def Q₃ (x : ℝ) := (T x)^14*(L x)^12
def Q₄ (x : ℝ) := (T x)^5*(L x)^5

def mean (N Q : ℝ → ℝ) := (∫ t in (-1:ℝ)..1, N (X t) / Q (X t))/2

end StableBall.Spectral
