CC ?= cc
CFLAGS ?= -O2 -std=c11 -Wall -Wextra -Wpedantic
LDFLAGS ?=

all: mockingbird

mockingbird: mockingbird.c
	$(CC) $(CFLAGS) -o $@ mockingbird.c $(LDFLAGS)

test: mockingbird
	./test.sh

clean:
	rm -f mockingbird

.PHONY: all test clean
